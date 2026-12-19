// ARC Pro Tuner: throttle profiles, power and brake for the Scalextric ARC Pro powerbase.
// Protocol reference: doc/protocol.md

// ---------------------------------------------------------------------------
// Constants
// ---------------------------------------------------------------------------

const ble = (short) => `0000${short.toString(16).padStart(4, '0')}-0000-1000-8000-00805f9b34fb`;

const UUID = {
  service: ble(0x3b08),
  throttle: ble(0x3b09),
  command: ble(0x3b0a),
  slot: ble(0x3b0b),
  profile: (carId) => ble(0xff00 + carId), // FF01..FF06
};

// Services Web Bluetooth is allowed to open. The FF0x profile characteristics are
// not confirmed to live in 0x3B08, so two common vendor services are listed too.
const OPTIONAL_SERVICES = [UUID.service, 'device_information', ble(0xff00), ble(0xfff0)];

const CAR_COUNT = 6;
const TRIGGER_MAX = 63;
const PROFILE_LENGTH = 64;
const PROFILE_CHUNK = 16;
const PACKET_LENGTH = 20;
const NO_CONTROLLER = 255; // controller version byte when no controller is plugged in
const TICKS_PER_SECOND = 100; // powerbase timestamps are in hundredths of a second
const LAP_HISTORY = 5;

const CommandState = {
  NO_POWER: 0,
  RACING: 3,
};

const CAR_COLORS = [
  { name: 'rouge', css: '#e53935' },
  { name: 'verte', css: '#43a047' },
  { name: 'bleue', css: '#1e88e5' },
  { name: 'jaune', css: '#fbc02d' },
  { name: 'orange', css: '#fb8c00' },
  { name: 'blanche', css: '#f2f2f2' },
];

// Curve canvas: inner padding (canvas pixels) and colors.
const GRAPH = { pad: 24, grid: '#22272d', reference: '#3a414a', label: '#6b737d', cap: 'rgba(255, 255, 255, .04)' };

const PRESETS = {
  linear: { label: "Linéaire (d'usine)", deadzone: 0, start: 0, max: 100, curve: 1 },
  soft: { label: 'Doux', deadzone: 2, start: 5, max: 85, curve: 1.4 },
  verySoft: { label: 'Très doux', deadzone: 3, start: 5, max: 70, curve: 1.8 },
  punchy: { label: 'Nerveux', deadzone: 0, start: 10, max: 100, curve: 0.7 },
  beginner: { label: 'Débutant', deadzone: 3, start: 5, max: 50, curve: 1.3 },
};
const CUSTOM_PRESET = 'custom';

const DEFAULT_CAR = { power: 100, brake: 0, paceSpeed: 30, preset: 'linear', ...PRESETS.linear };
delete DEFAULT_CAR.label;

const STORAGE_KEY = 'arc-tuner/settings/v1';
const PRESETS_KEY = 'arc-tuner/presets/v1';
const USER_PRESET_PREFIX = 'user:';
const EXPORT_FORMAT = 'arc-tuner';
const EXPORT_VERSION = 1;

// ---------------------------------------------------------------------------
// Protocol: pure encoders / decoders
// ---------------------------------------------------------------------------

const clamp = (value, min, max) => Math.min(max, Math.max(min, value));

/** Power in percent (0..100) to the 6-bit power multiplier (0..63). */
const percentToMultiplier = (percent) => Math.round((clamp(percent, 0, 100) * TRIGGER_MAX) / 100);

const GHOST_BIT = 0x80;

/**
 * 20-byte Command payload: [state, power x6, rumble x6, brake x6, kers mask].
 * A car with pace set runs as a ghost: the powerbase drives it at paceSpeed, without a controller.
 */
function encodeCommand(state, cars) {
  const packet = new Uint8Array(PACKET_LENGTH);
  packet[0] = state;
  cars.forEach((car, i) => {
    // Bits 0-5 power, bit 6 unknown (kept off), bit 7 ghost.
    packet[1 + i] = car.pace
      ? GHOST_BIT | percentToMultiplier(car.paceSpeed)
      : percentToMultiplier(car.power);
    packet[7 + i] = 0; // rumble
    packet[13 + i] = clamp(car.brake, 0, 255);
  });
  packet[19] = 0; // KERS mask
  return packet;
}

/** 64 profile values to four 20-byte packets: [chunk index, 16 values, 3 bytes padding]. */
function encodeProfile(values) {
  const packets = [];
  for (let chunk = 0; chunk < PROFILE_LENGTH / PROFILE_CHUNK; chunk++) {
    const packet = new Uint8Array(PACKET_LENGTH);
    packet[0] = chunk;
    packet.set(values.slice(chunk * PROFILE_CHUNK, (chunk + 1) * PROFILE_CHUNK), 1);
    packets.push(packet);
  }
  return packets;
}

/** 20-byte Throttle notification. */
function decodeThrottle(view) {
  const flags = view.getUint8(11);
  const cars = [];
  for (let i = 0; i < CAR_COUNT; i++) {
    const byte = view.getUint8(1 + i);
    cars.push({
      trigger: byte & 0x3f,
      brake: Boolean(byte & 0x40),
      lane: Boolean(byte & 0x80),
      controllerVersion: view.getUint8(14 + i),
      present: view.getUint8(14 + i) !== NO_CONTROLLER,
    });
  }
  return {
    sequence: view.getUint8(0),
    timestamp: view.getUint32(7, true),
    digital: Boolean(flags & 0x01),
    picVersion: view.getUint8(12),
    baseVersion: view.getUint8(13),
    cars,
  };
}

/** 18-byte Slot notification: a car crossed the finish line or the pit lane sensor. */
function decodeSlot(view) {
  return {
    sequence: view.getUint8(0),
    carId: view.getUint8(1),
    finish: [view.getUint32(2, true), view.getUint32(6, true)],
    pit: [view.getUint32(10, true), view.getUint32(14, true)],
  };
}

// ---------------------------------------------------------------------------
// Lap timing
// ---------------------------------------------------------------------------

/**
 * Lap times of one car. Slot gives the time of the last pass on each lane:
 * a lap is the gap between two successive passes, whatever the lane.
 */
class LapTimer {
  #lastPass = null;
  laps = [];

  get best() {
    return this.laps.length ? Math.min(...this.laps) : null;
  }

  /** New pass from a Slot packet. Returns { lane, lap } (lap null if unknown), or null if nothing changed. */
  pass(finish) {
    const time = Math.max(...finish);
    if (!time || time === this.#lastPass) return null;
    const lane = finish[0] === time ? 1 : 2;
    const previous = this.#lastPass;
    this.#lastPass = time;
    // First pass seen, or the powerbase clock restarted: no previous pass to measure from.
    if (previous === null || time < previous) return { lane, lap: null };
    const lap = time - previous;
    this.laps.push(lap);
    return { lane, lap };
  }

  /** Forget the last pass, so the next one starts a new lap (after a reconnection). */
  restart() {
    this.#lastPass = null;
  }

  clear() {
    this.restart();
    this.laps = [];
  }
}

const formatLap = (ticks) => (ticks === null ? '—' : `${(ticks / TICKS_PER_SECOND).toFixed(2)} s`);

// ---------------------------------------------------------------------------
// Throttle profile math
// ---------------------------------------------------------------------------

/**
 * Builds a 64-value profile (0..255) from the curve settings.
 * deadzone: notches that give no power, start/max: output range in percent,
 * curve: exponent (1 linear, > 1 softer start, < 1 more aggressive).
 */
function buildProfile({ deadzone, start, max, curve }) {
  const top = PROFILE_LENGTH - 1;
  const low = Math.min(start, max);
  const values = [];
  for (let i = 0; i < PROFILE_LENGTH; i++) {
    if (i < deadzone) {
      values.push(0);
      continue;
    }
    const x = deadzone >= top ? 1 : (i - deadzone) / (top - deadzone);
    const percent = low + (max - low) * x ** curve;
    values.push(Math.round(percent * 2.55));
  }
  return values;
}

// ---------------------------------------------------------------------------
// Settings persisted in localStorage
// ---------------------------------------------------------------------------

const toNumber = (value, fallback, min, max) =>
  Number.isFinite(Number(value)) ? clamp(Number(value), min, max) : fallback;

/** Validates a profile coming from storage or an imported file. */
function sanitizeProfile(raw = {}) {
  const base = PRESETS.linear;
  const profile = {
    deadzone: Math.round(toNumber(raw.deadzone, base.deadzone, 0, 20)),
    start: Math.round(toNumber(raw.start, base.start, 0, 60)),
    max: Math.round(toNumber(raw.max, base.max, 10, 100)),
    curve: toNumber(raw.curve, base.curve, 0.3, 3),
  };
  const hasValues = Array.isArray(raw.values) && raw.values.length === PROFILE_LENGTH;
  profile.values = hasValues ? raw.values.map((v) => Math.round(toNumber(v, 0, 0, 255))) : buildProfile(profile);
  return profile;
}

function sanitizeCar(raw = {}) {
  return {
    ...sanitizeProfile(raw),
    power: Math.round(toNumber(raw.power, DEFAULT_CAR.power, 0, 100)),
    brake: Math.round(toNumber(raw.brake, DEFAULT_CAR.brake, 0, 255)),
    paceSpeed: Math.round(toNumber(raw.paceSpeed, DEFAULT_CAR.paceSpeed, 0, 100)),
    preset: typeof raw.preset === 'string' ? raw.preset : DEFAULT_CAR.preset,
  };
}

// Object.fromEntries defines own properties, so any name (even "__proto__") is kept.
function sanitizePresets(raw) {
  if (!raw || typeof raw !== 'object') return {};
  return Object.fromEntries(
    Object.entries(raw)
      .map(([name, profile]) => [String(name).trim().slice(0, 40), profile])
      .filter(([name]) => name)
      .map(([name, profile]) => [name, sanitizeProfile(profile)]),
  );
}

function loadSettings() {
  try {
    const saved = JSON.parse(localStorage.getItem(STORAGE_KEY));
    if (Array.isArray(saved?.cars) && saved.cars.length === CAR_COUNT) {
      return saved.cars.map(sanitizeCar);
    }
  } catch {
    // Corrupted storage: fall back to defaults.
  }
  return Array.from({ length: CAR_COUNT }, () => sanitizeCar({}));
}

function saveSettings(cars) {
  localStorage.setItem(STORAGE_KEY, JSON.stringify({ cars }));
}

function loadUserPresets() {
  try {
    return sanitizePresets(JSON.parse(localStorage.getItem(PRESETS_KEY)));
  } catch {
    return {};
  }
}

function saveUserPresets(presets) {
  localStorage.setItem(PRESETS_KEY, JSON.stringify(presets));
}

// ---------------------------------------------------------------------------
// Export / import as a JSON file
// ---------------------------------------------------------------------------

function exportToFile(cars, presets) {
  const data = {
    format: EXPORT_FORMAT,
    version: EXPORT_VERSION,
    exportedAt: new Date().toISOString(),
    presets,
    cars,
  };
  const url = URL.createObjectURL(new Blob([JSON.stringify(data, null, 2)], { type: 'application/json' }));
  const link = Object.assign(document.createElement('a'), {
    href: url,
    download: `arc-tuner-${new Date().toISOString().slice(0, 10)}.json`,
  });
  link.click();
  URL.revokeObjectURL(url);
}

/** Reads an export file. Returns validated presets, and the 6 cars if present. */
async function importFromFile(file) {
  const data = JSON.parse(await file.text());
  if (data?.format !== EXPORT_FORMAT) throw new Error("ce n'est pas un export ARC Pro Tuner");
  const cars = Array.isArray(data.cars) && data.cars.length === CAR_COUNT ? data.cars.map(sanitizeCar) : null;
  return { presets: sanitizePresets(data.presets), cars };
}

// ---------------------------------------------------------------------------
// Log
// ---------------------------------------------------------------------------

const logBox = document.getElementById('log');

function log(message, level = 'info') {
  const line = document.createElement('div');
  line.className = level;
  line.textContent = `${new Date().toLocaleTimeString()}  ${message}`;
  logBox.prepend(line);
  if (level === 'error') console.error(message);
}

// ---------------------------------------------------------------------------
// Powerbase: Web Bluetooth connection
// ---------------------------------------------------------------------------

class Powerbase extends EventTarget {
  #device = null;
  #command = null;
  #profiles = new Map();
  #queue = Promise.resolve();
  #commandPending = false;
  #onDisconnect = () => this.#emit('disconnect');

  get connected() {
    return Boolean(this.#device?.gatt.connected);
  }

  async connect() {
    this.#device = await navigator.bluetooth.requestDevice({
      filters: [{ services: [UUID.service] }, { namePrefix: 'Scalextric' }],
      optionalServices: OPTIONAL_SERVICES,
    });
    this.#device.removeEventListener('gattserverdisconnected', this.#onDisconnect);
    this.#device.addEventListener('gattserverdisconnected', this.#onDisconnect);

    try {
      await this.#initialize(await this.#device.gatt.connect());
      return { name: this.#device.name, powered: await this.#readPowered() };
    } catch (error) {
      // Never leave a half-initialized link open: close it so a retry starts clean.
      this.disconnect();
      throw error;
    }
  }

  disconnect() {
    if (this.connected) this.#device.gatt.disconnect();
    this.#command = null;
  }

  /**
   * Sends the Command packet. Calls made while a write is pending are merged:
   * only the latest state is sent, so dragging a slider does not flood the link.
   */
  sendCommand(getPacket) {
    if (this.#commandPending) return this.#queue;
    this.#commandPending = true;
    return this.#enqueue(() => {
      this.#commandPending = false;
      return this.#command.writeValueWithResponse(getPacket());
    });
  }

  sendProfile(carId, values) {
    const characteristic = this.#profiles.get(carId);
    if (!characteristic) return Promise.reject(new Error(`Profil ${carId} indisponible`));
    return this.#enqueue(async () => {
      for (const packet of encodeProfile(values)) {
        await characteristic.writeValueWithResponse(packet);
      }
    });
  }

  async #initialize(server) {
    const services = await server.getPrimaryServices();
    const characteristics = await this.#collectCharacteristics(services);

    this.#profiles.clear();
    this.#command = characteristics.get(UUID.command);
    if (!this.#command) throw new Error('Caractéristique Command (3B0A) introuvable');

    for (let carId = 1; carId <= CAR_COUNT; carId++) {
      const profile = characteristics.get(UUID.profile(carId));
      if (profile) this.#profiles.set(carId, profile);
    }
    if (this.#profiles.size < CAR_COUNT) {
      const found = services.map((s) => s.uuid.slice(4, 8)).join(', ');
      log(`Profils introuvables (${this.#profiles.size}/6). Services vus : ${found}`, 'error');
    }

    const throttle = characteristics.get(UUID.throttle);
    if (throttle) {
      throttle.addEventListener('characteristicvaluechanged', (event) =>
        this.#emit('throttle', decodeThrottle(event.target.value)),
      );
      await throttle.startNotifications();
    }

    const slot = characteristics.get(UUID.slot);
    if (!slot) {
      log('Caractéristique Slot (3B0B) introuvable : pas de chrono', 'error');
      return;
    }
    slot.addEventListener('characteristicvaluechanged', (event) =>
      this.#emit('slot', decodeSlot(event.target.value)),
    );
    try {
      await slot.startNotifications();
    } catch (error) {
      log(`Chrono indisponible : ${error.message}`, 'error');
    }
  }

  // GATT allows one operation at a time: every write goes through this queue.
  #enqueue(task) {
    const run = this.#queue.then(task);
    this.#queue = run.catch(() => {});
    return run;
  }

  async #collectCharacteristics(services) {
    const map = new Map();
    for (const service of services) {
      try {
        for (const characteristic of await service.getCharacteristics()) {
          map.set(characteristic.uuid, characteristic);
        }
      } catch (error) {
        log(`Service ${service.uuid} illisible : ${error.message}`, 'error');
      }
    }
    return map;
  }

  async #readPowered() {
    try {
      const state = (await this.#command.readValue()).getUint8(0);
      return state >= 2 && state <= 4;
    } catch {
      return false;
    }
  }

  #emit(type, detail) {
    this.dispatchEvent(new CustomEvent(type, { detail }));
  }
}

// ---------------------------------------------------------------------------
// UI: one card per car
// ---------------------------------------------------------------------------

const SLIDER_FORMAT = {
  power: (v) => `${v} %`,
  brake: (v) => String(v),
  paceSpeed: (v) => `${v} %`,
  deadzone: (v) => String(v),
  start: (v) => `${v} %`,
  max: (v) => `${v} %`,
  curve: (v) => Number(v).toFixed(2),
};
const PROFILE_KEYS = ['deadzone', 'start', 'max', 'curve'];

class CarCard {
  constructor({
    carId,
    settings,
    getUserPresets,
    onCommandChange,
    onProfileChange,
    onSend,
    onCopy,
    onSavePreset,
    onDeletePreset,
  }) {
    this.carId = carId;
    this.settings = settings;
    this.live = null;
    this.timer = new LapTimer();
    // Pace car (ghost mode) is never saved: a car must not start on its own at the next connection.
    this.pace = false;
    this.getUserPresets = getUserPresets;
    this.callbacks = { onCommandChange, onProfileChange };

    const root = document.getElementById('car-template').content.firstElementChild.cloneNode(true);
    const color = CAR_COLORS[carId - 1];
    this.color = color.css;
    root.style.setProperty('--car', color.css);
    root.querySelector('.name').textContent = `Voiture ${carId} · ${color.name}`;

    this.el = {
      root,
      version: root.querySelector('.version'),
      bar: root.querySelector('.live i'),
      flags: root.querySelector('.flags'),
      lapCount: root.querySelector('.lap-count'),
      lapLast: root.querySelector('.lap-last'),
      lapBest: root.querySelector('.lap-best'),
      lapList: root.querySelector('.lap-list'),
      canvas: root.querySelector('canvas'),
      preset: root.querySelector('.preset'),
      send: root.querySelector('.send'),
      pace: root.querySelector('.pace'),
      deletePreset: root.querySelector('.delete-preset'),
      sliders: [...root.querySelectorAll('input[type="range"]')],
    };

    this.#bindPresetSelect();
    this.#bindSliders();
    this.#bindDrawing();
    this.el.send.addEventListener('click', () => onSend(this));
    this.el.pace.addEventListener('click', () => this.setPace(!this.pace, true));
    root.querySelector('.copy').addEventListener('click', () => onCopy(this));
    root.querySelector('.reset').addEventListener('click', () => this.resetProfile());
    root.querySelector('.save-preset').addEventListener('click', () => onSavePreset(this));
    this.el.deletePreset.addEventListener('click', () => onDeletePreset(this.settings.preset.slice(USER_PRESET_PREFIX.length)));

    this.refresh();
    this.renderLaps();
  }

  setConnected(connected) {
    this.el.send.disabled = !connected;
    this.el.pace.disabled = !connected;
    if (!connected) this.setPace(false);
  }

  /** Turns the pace car on or off; notify sends the new Command. */
  setPace(on, notify = false) {
    if (this.pace === on) return;
    this.pace = on;
    this.el.pace.classList.toggle('on', on);
    this.el.pace.setAttribute('aria-pressed', String(on));
    this.#renderFlags();
    if (notify) this.callbacks.onCommandChange(this);
  }

  setLive(live) {
    this.live = live;
    const { present } = live;
    this.el.bar.style.width = `${(live.trigger / TRIGGER_MAX) * 100}%`;
    this.el.version.textContent = present ? `manette v${live.controllerVersion}` : '—';
    this.#renderFlags();
    this.draw();
  }

  #renderFlags() {
    const live = this.live;
    const controller = live?.present
      ? `gâchette ${live.trigger}/${TRIGGER_MAX}${live.brake ? ' · FREIN' : ''}${live.lane ? ' · VOIE' : ''}`
      : 'manette absente';
    this.el.flags.textContent = this.pace ? `PACE CAR · ${controller}` : controller;
  }

  /** Records a pass from a Slot packet. Returns the pass, or null if nothing changed. */
  addPass(finish) {
    const pass = this.timer.pass(finish);
    if (pass) this.renderLaps();
    return pass;
  }

  clearLaps() {
    this.timer.clear();
    this.renderLaps();
  }

  renderLaps() {
    const { laps, best } = this.timer;
    this.el.lapCount.textContent = `${laps.length} tour${laps.length > 1 ? 's' : ''}`;
    this.el.lapLast.textContent = formatLap(laps.at(-1) ?? null);
    this.el.lapBest.textContent = formatLap(best);
    this.el.lapList.replaceChildren(
      ...laps
        .map((lap, i) => ({ lap, number: i + 1 }))
        .slice(-LAP_HISTORY)
        .reverse()
        .map(({ lap, number }) => {
          const item = document.createElement('li');
          item.textContent = `${number}. ${formatLap(lap)}`;
          item.classList.toggle('best', lap === best);
          return item;
        }),
    );
  }

  /** Back to the factory linear curve. Power and brake are left as they are. */
  resetProfile() {
    this.applyProfile({ ...PRESETS.linear, preset: 'linear', values: buildProfile(PRESETS.linear) });
  }

  /** Replaces the profile settings (preset or copy from another car). */
  applyProfile({ deadzone, start, max, curve, preset, values }) {
    Object.assign(this.settings, { deadzone, start, max, curve, preset, values: [...values] });
    this.refresh();
    this.callbacks.onProfileChange(this);
  }

  refresh() {
    for (const slider of this.el.sliders) {
      const key = slider.dataset.key;
      slider.value = this.settings[key];
      slider.nextElementSibling.textContent = SLIDER_FORMAT[key](this.settings[key]);
    }
    this.updatePresetOptions();
  }

  /** Rebuilds the preset list: built-in presets, then the user's saved profiles. */
  updatePresetOptions() {
    const select = this.el.preset;
    const builtIn = Object.entries(PRESETS).map(([key, preset]) => new Option(preset.label, key));
    const saved = document.createElement('optgroup');
    saved.label = 'Mes profils';
    saved.append(...Object.keys(this.getUserPresets()).sort().map((name) => new Option(name, USER_PRESET_PREFIX + name)));
    select.replaceChildren(...builtIn, ...(saved.children.length ? [saved] : []), new Option('Personnalisé', CUSTOM_PRESET));

    if (![...select.options].some((option) => option.value === this.settings.preset)) {
      this.settings.preset = CUSTOM_PRESET;
    }
    select.value = this.settings.preset;
    this.el.deletePreset.hidden = !this.settings.preset.startsWith(USER_PRESET_PREFIX);
    this.draw();
  }

  #markCustom() {
    this.settings.preset = CUSTOM_PRESET;
    this.el.preset.value = CUSTOM_PRESET;
    this.el.deletePreset.hidden = true;
  }

  draw() {
    const { canvas } = this.el;
    const ctx = canvas.getContext('2d');
    const { width: w, height: h } = canvas;
    const { pad } = GRAPH;
    const x = (i) => pad + ((w - 2 * pad) * i) / (PROFILE_LENGTH - 1);
    const y = (v) => h - pad - ((h - 2 * pad) * v) / 255;
    const line = (x1, y1, x2, y2) => {
      ctx.beginPath();
      ctx.moveTo(x1, y1);
      ctx.lineTo(x2, y2);
      ctx.stroke();
    };

    ctx.clearRect(0, 0, w, h);

    ctx.strokeStyle = GRAPH.grid;
    ctx.lineWidth = 1;
    for (let k = 0; k <= 4; k++) {
      const gx = pad + ((w - 2 * pad) * k) / 4;
      const gy = pad + ((h - 2 * pad) * k) / 4;
      line(pad, gy, w - pad, gy);
      line(gx, pad, gx, h - pad);
    }

    // Factory linear profile, for reference.
    ctx.setLineDash([6, 6]);
    ctx.strokeStyle = GRAPH.reference;
    line(x(0), y(3), x(PROFILE_LENGTH - 1), y(255));
    ctx.setLineDash([]);

    // The powerbase caps the curve with the power setting: shade what is cut off.
    const cap = y((this.settings.power / 100) * 255);
    ctx.fillStyle = GRAPH.cap;
    ctx.fillRect(pad, pad, w - 2 * pad, cap - pad);

    ctx.strokeStyle = this.color;
    ctx.lineWidth = 3;
    ctx.beginPath();
    this.settings.values.forEach((v, i) => (i ? ctx.lineTo(x(i), y(v)) : ctx.moveTo(x(i), y(v))));
    ctx.stroke();

    if (this.live?.present) {
      const i = this.live.trigger;
      ctx.fillStyle = '#fff';
      ctx.beginPath();
      ctx.arc(x(i), y(this.settings.values[i]), 7, 0, 2 * Math.PI);
      ctx.fill();
    }

    ctx.fillStyle = GRAPH.label;
    ctx.font = '20px system-ui';
    ctx.fillText('gâchette →', w - pad - 110, h - 4);
    ctx.save();
    ctx.translate(16, pad + 70);
    ctx.rotate(-Math.PI / 2);
    ctx.fillText('sortie', 0, 0);
    ctx.restore();
  }


  #bindPresetSelect() {
    this.el.preset.addEventListener('change', () => {
      const key = this.el.preset.value;
      if (key.startsWith(USER_PRESET_PREFIX)) {
        const saved = this.getUserPresets()[key.slice(USER_PRESET_PREFIX.length)];
        if (saved) this.applyProfile({ ...saved, preset: key });
      } else if (PRESETS[key]) {
        this.applyProfile({ ...PRESETS[key], preset: key, values: buildProfile(PRESETS[key]) });
      }
    });
  }

  #bindSliders() {
    for (const slider of this.el.sliders) {
      slider.addEventListener('input', () => {
        const key = slider.dataset.key;
        this.settings[key] = Number(slider.value);
        slider.nextElementSibling.textContent = SLIDER_FORMAT[key](this.settings[key]);

        if (PROFILE_KEYS.includes(key)) {
          this.settings.values = buildProfile(this.settings);
          this.#markCustom();
          this.callbacks.onProfileChange(this);
        } else {
          this.callbacks.onCommandChange(this);
        }
        this.draw();
      });
    }
  }

  // Draw the curve with a finger or the mouse.
  #bindDrawing() {
    const { canvas } = this.el;
    let last = null;

    // Pointer position to (notch, value), in canvas pixels so the padding matches draw().
    const pointAt = (event) => {
      const rect = canvas.getBoundingClientRect();
      const { pad } = GRAPH;
      const cx = ((event.clientX - rect.left) * canvas.width) / rect.width;
      const cy = ((event.clientY - rect.top) * canvas.height) / rect.height;
      const i = Math.round(((cx - pad) / (canvas.width - 2 * pad)) * (PROFILE_LENGTH - 1));
      const v = Math.round(((canvas.height - pad - cy) / (canvas.height - 2 * pad)) * 255);
      return { i: clamp(i, 0, PROFILE_LENGTH - 1), v: clamp(v, 0, 255) };
    };

    const paint = (event) => {
      const point = pointAt(event);
      const from = last ?? point;
      const steps = Math.max(1, Math.abs(point.i - from.i));
      for (let s = 0; s <= steps; s++) {
        const i = Math.round(from.i + ((point.i - from.i) * s) / steps);
        this.settings.values[i] = Math.round(from.v + ((point.v - from.v) * s) / steps);
      }
      last = point;
      this.draw();
    };

    canvas.addEventListener('pointerdown', (event) => {
      canvas.setPointerCapture(event.pointerId);
      last = null;
      paint(event);
    });
    canvas.addEventListener('pointermove', (event) => {
      if (canvas.hasPointerCapture(event.pointerId)) paint(event);
    });
    canvas.addEventListener('pointerup', () => {
      last = null;
      this.#markCustom();
      this.callbacks.onProfileChange(this);
    });
  }
}

// ---------------------------------------------------------------------------
// App
// ---------------------------------------------------------------------------

function main() {
  const settings = loadSettings();
  let userPresets = loadUserPresets();
  const powerbase = new Powerbase();
  let trackPowered = false;

  const ui = {
    status: document.getElementById('status'),
    statusDot: document.getElementById('status-dot'),
    connect: document.getElementById('btn-connect'),
    disconnect: document.getElementById('btn-disconnect'),
    powerOn: document.getElementById('btn-power-on'),
    powerOff: document.getElementById('btn-power-off'),
    sendAll: document.getElementById('btn-send-all'),
    clearLaps: document.getElementById('btn-clear-laps'),
    exportFile: document.getElementById('btn-export'),
    importFile: document.getElementById('btn-import'),
    importInput: document.getElementById('import-file'),
  };

  const refreshPresetLists = () => {
    for (const card of cards) card.updatePresetOptions();
    saveSettings(settings);
  };

  const savePreset = (card) => {
    const current = card.settings.preset.startsWith(USER_PRESET_PREFIX)
      ? card.settings.preset.slice(USER_PRESET_PREFIX.length)
      : '';
    const name = window.prompt('Nom du profil', current)?.trim().slice(0, 40);
    if (!name) return;
    const existing = Object.hasOwn(userPresets, name) ? userPresets[name] : null;
    const unchanged = existing && existing.values.every((v, i) => v === card.settings.values[i]);
    if (existing && !unchanged && !window.confirm(`Remplacer le profil « ${name} » ?`)) return;

    userPresets = { ...userPresets, [name]: sanitizeProfile(card.settings) };
    saveUserPresets(userPresets);
    card.settings.preset = USER_PRESET_PREFIX + name;
    refreshPresetLists();
    log(`Profil « ${name} » enregistré`, 'ok');
  };

  const deletePreset = (name) => {
    if (!window.confirm(`Supprimer le profil « ${name} » ?`)) return;
    const { [name]: _removed, ...rest } = userPresets;
    userPresets = rest;
    saveUserPresets(userPresets);
    refreshPresetLists(); // Cards that used it switch to « Personnalisé » and keep their curve.
    log(`Profil « ${name} » supprimé`);
  };

  const importSettings = async (file) => {
    try {
      const imported = await importFromFile(file);
      userPresets = { ...userPresets, ...imported.presets };
      saveUserPresets(userPresets);
      if (imported.cars) imported.cars.forEach((car, i) => Object.assign(settings[i], car));
      for (const card of cards) card.refresh();
      saveSettings(settings);
      const count = Object.keys(imported.presets).length;
      log(`Import : ${count} profil(s)${imported.cars ? ' et réglages des 6 voitures' : ''}`, 'ok');
      if (imported.cars) sendCommand().catch((error) => log(`Commande : ${error.message}`, 'error'));
    } catch (error) {
      log(`Import impossible : ${error.message}`, 'error');
    }
  };

  const commandPacket = () =>
    encodeCommand(
      trackPowered ? CommandState.RACING : CommandState.NO_POWER,
      cards.map((card) => ({ ...card.settings, pace: card.pace })),
    );

  const sendCommand = () => (powerbase.connected ? powerbase.sendCommand(commandPacket) : Promise.resolve());

  const sendProfile = async (card) => {
    try {
      await powerbase.sendProfile(card.carId, card.settings.values);
      log(`Profil ${card.carId} envoyé`, 'ok');
    } catch (error) {
      log(`Profil ${card.carId} : ${error.message}`, 'error');
    }
  };

  const cards = settings.map(
    (carSettings, i) =>
      new CarCard({
        carId: i + 1,
        settings: carSettings,
        getUserPresets: () => userPresets,
        onSavePreset: savePreset,
        onDeletePreset: deletePreset,
        onCommandChange: () => {
          saveSettings(settings);
          sendCommand().catch((error) => log(`Commande : ${error.message}`, 'error'));
        },
        onProfileChange: () => saveSettings(settings),
        onSend: sendProfile,
        onCopy: (source) => {
          for (const card of cards) if (card !== source) card.applyProfile(source.settings);
          log(`Profil ${source.carId} copié vers toutes les voitures`);
        },
      }),
  );
  document.getElementById('cars').append(...cards.map((card) => card.el.root));

  const setConnected = (connected, label) => {
    ui.status.textContent = label;
    ui.statusDot.classList.toggle('on', connected);
    ui.connect.disabled = connected || !navigator.bluetooth;
    ui.disconnect.disabled = !connected;
    for (const button of [ui.powerOn, ui.powerOff, ui.sendAll]) button.disabled = !connected;
    for (const card of cards) card.setConnected(connected);
  };

  // The requested state is kept even if the write fails: the next Command write
  // carries it again, so an old failure can never bring back an older state.
  const setTrackPower = async (on) => {
    trackPowered = on;
    try {
      await sendCommand();
      log(on ? 'Courant ON' : 'Courant OFF', 'ok');
    } catch (error) {
      log(`Courant ${on ? 'ON' : 'OFF'} non envoyé : ${error.message}`, 'error');
    }
  };

  // Throttle notifications arrive many times per second: render once per frame.
  let pendingThrottle = null;
  powerbase.addEventListener('throttle', ({ detail }) => {
    if (!pendingThrottle) {
      requestAnimationFrame(() => {
        pendingThrottle.cars.forEach((live, i) => cards[i].setLive(live));
        pendingThrottle = null;
      });
    }
    pendingThrottle = detail;
  });

  powerbase.addEventListener('slot', ({ detail }) => {
    const card = cards[detail.carId - 1];
    if (!card) return;
    const pass = card.addPass(detail.finish);
    if (pass?.lap) log(`Voiture ${detail.carId} : ${formatLap(pass.lap)} (voie ${pass.lane})`);
  });

  powerbase.addEventListener('disconnect', () => {
    for (const card of cards) card.timer.restart();
    setConnected(false, 'Déconnecté');
    log('Powerbase déconnectée', 'error');
  });

  ui.disconnect.addEventListener('click', () => powerbase.disconnect());
  ui.connect.addEventListener('click', async () => {
    try {
      ui.status.textContent = 'Connexion…';
      const { name, powered } = await powerbase.connect();
      trackPowered = powered;
      setConnected(true, `Connecté : ${name ?? 'powerbase'}`);
      log(`Connecté à ${name ?? 'la powerbase'} (courant ${powered ? 'ON' : 'OFF'})`, 'ok');
    } catch (error) {
      setConnected(false, 'Déconnecté');
      log(`Connexion : ${error.message}`, 'error');
    }
  });

  ui.powerOn.addEventListener('click', () => setTrackPower(true));
  ui.powerOff.addEventListener('click', () => setTrackPower(false));
  ui.exportFile.addEventListener('click', () => exportToFile(settings, userPresets));
  ui.importFile.addEventListener('click', () => ui.importInput.click());
  ui.importInput.addEventListener('change', () => {
    const [file] = ui.importInput.files;
    ui.importInput.value = '';
    if (file) importSettings(file);
  });
  ui.clearLaps.addEventListener('click', () => {
    for (const card of cards) card.clearLaps();
    log('Chronos remis à zéro');
  });
  ui.sendAll.addEventListener('click', async () => {
    for (const card of cards) await sendProfile(card);
  });

  setConnected(false, 'Déconnecté');
  if (!navigator.bluetooth) {
    document.getElementById('unsupported').style.display = 'block';
    ui.connect.disabled = true;
  }
}

main();
