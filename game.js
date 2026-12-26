'use strict';
const PRAISE = 'आई शाबाश', TAUNT = 'खेल खतम बेटा', BALLOON = 'मुझको क्यों तोड़ा?';
const MENU = 0, READY = 1, FLIGHT = 2, HIT = 3, CLEARED = 4, OVER = 5;
const FLIGHT_TIME = .5, ARROWS = 5;
// sky top, sky bottom, far hills, near hills, grass top, grass bottom
const THEMES = [
  ['#2E9BE6', '#CDF1F4', '#8DB9CF', '#5E9F86', '#7CC651', '#2F7D3A'],
  ['#5B3F9E', '#FFB26B', '#B56B86', '#77476F', '#B08A45', '#54452A'],
  ['#0B1437', '#3D5C9C', '#2C4177', '#1C2C55', '#2B6153', '#10291F'],
  ['#F08FB0', '#FFF0C9', '#C4A3C6', '#8B86AE', '#8FCB7B', '#3A7A58']];
const CONFETTI = ['#FFD43B', '#EF4444', '#2F9BE8', '#4ADE80', '#FF7AC6', '#FFFFFF'];
const canvas = document.getElementById('game'), c = canvas.getContext('2d');
const { sin, cos, min, max, abs, hypot, PI, random } = Math;

const store = {
  get(k, d) { try { return JSON.parse(localStorage.getItem('bullseye.' + k)) ?? d; } catch { return d; } },
  set(k, v) { try { localStorage.setItem('bullseye.' + k, JSON.stringify(v)); } catch { } }
};

// ---------- sound: synthesized, no audio files ----------
let muted = store.get('muted', false), actx = null, buffers = null;
const bell = (t, f) => t < 0 ? 0 : .3 * sin(2 * PI * f * t) * Math.exp(-t * 6) * min(1, t * 400);
const SOUNDS = {
  shoot: [.35, (t, n) => .6 * sin(2 * PI * (150 * t + 25 * sin(t * 9))) * Math.exp(-t * 14) + .35 * n * Math.exp(-t * 11) * min(1, t * 30)],
  thud: [.22, (t, n) => .8 * sin(2 * PI * 95 * t) * Math.exp(-t * 26) + .45 * n * Math.exp(-t * 60)],
  bull: [.9, t => bell(t, 880) + bell(t - .09, 1108.7) + bell(t - .18, 1318.5)],
  pop: [.12, (t, n) => n * Math.exp(-t * 55) * .7 + .5 * sin(2 * PI * (700 - 2500 * t) * t) * Math.exp(-t * 35)],
  win: [.8, t => bell(t, 523.3) + bell(t - .11, 659.3) + bell(t - .22, 784) + bell(t - .33, 1046.5)],
  lose: [.7, t => bell(t, 392) + bell(t - .16, 330) + bell(t - .32, 262)]
};
// Browsers only allow sound after a tap, so this runs from the tap handler.
function unlockAudio() {
  const AC = window.AudioContext || window.webkitAudioContext;
  if (AC && !actx) {
    actx = new AC(); buffers = {};
    for (const [name, [len, fn]] of Object.entries(SOUNDS)) {
      const n = Math.floor(22050 * len), b = actx.createBuffer(1, n, 22050), d = b.getChannelData(0);
      for (let i = 0; i < n; i++) d[i] = max(-1, min(1, fn(i / 22050, random() * 2 - 1) * min(1, (n - i) / 400) * .8));
      buffers[name] = b;
    }
    if (window.speechSynthesis) {
      const quiet = new SpeechSynthesisUtterance(' ');
      quiet.volume = 0; speechSynthesis.speak(quiet);
    }
  }
  if (actx && actx.state !== 'running') actx.resume();
}
function play(name) {
  if (muted || !actx) return;
  const s = actx.createBufferSource();
  s.buffer = buffers[name]; s.connect(actx.destination); s.start();
}
function speak(words) {
  if (muted || !window.speechSynthesis) return;
  const say = new SpeechSynthesisUtterance(words);
  say.lang = 'hi-IN'; say.pitch = 1.15;
  const hindi = speechSynthesis.getVoices().find(v => v.lang.toLowerCase().startsWith('hi'));
  if (hindi) say.voice = hindi;
  speechSynthesis.cancel(); speechSynthesis.speak(say);
}

// ---------- state ----------
let w, h, u, horizon, topInset = 0, sky, grass, farHills, nearHills;
let state = MENU, level = 1, score = 0, levelScore = 0, arrows = 0, streak = 0, bulls = 0, newBest = false;
let best = store.get('best', 0), bestLevel = store.get('bestLevel', 1);
let time = 0, targetTime = 0, stateTime = 0, wind = 0, balloonTimer = 3, shake = 0, zoom = 0, tx, ty, tr;
let aiming = false, hold = 0, aimX = 0, aimY = 0, downX, downY, startX, startY, rx = 0, ry = 0;
let landX = 0, landY = 0, last = 0, pointer = null, downState = MENU;
let particles = [], popups = [], balloons = [], stuck = [];
let mainBtn = null, shareBtn = null, muteBtn = { x: 0, y: 0, r: 0 };

const theme = () => THEMES[((level - 1) >> 1) % THEMES.length];
const need = () => min(44, 22 + 2 * level);
const draw = () => aiming ? min(1, hold / .45) : 0;
function setState(s) { state = s; stateTime = 0; }

function resize() {
  const dpr = min(2.5, window.devicePixelRatio || 1);
  w = innerWidth; h = innerHeight;
  canvas.width = Math.round(w * dpr); canvas.height = Math.round(h * dpr);
  c.setTransform(canvas.width / w, 0, 0, canvas.height / h, 0, 0);
  u = min(w / 100, h / 180); horizon = h * .52;
  topInset = document.getElementById('safe').offsetHeight;
  farHills = hills(11, 7, .045); nearHills = hills(4, 4, .09);
  applyTheme(); moveTarget(); resetAim();
}
function hills(base, amp, freq) {
  const p = new Path2D(); p.moveTo(0, horizon + u);
  for (let x = 0; x <= w + u; x += u) {
    const k = x / u;
    p.lineTo(x, horizon - (base + amp * (sin(k * freq * 1.7 + base) * .6 + sin(k * freq * 3.9 + 1) * .4)) * u);
  }
  p.lineTo(w + u, horizon + u); p.closePath(); return p;
}
function applyTheme() {
  const t = theme();
  sky = c.createLinearGradient(0, 0, 0, horizon); sky.addColorStop(0, t[0]); sky.addColorStop(1, t[1]);
  grass = c.createLinearGradient(0, horizon, 0, h); grass.addColorStop(0, t[4]); grass.addColorStop(1, t[5]);
}

// ---------- rules ----------
function startGame() { score = streak = bulls = 0; newBest = false; startLevel(1); }
function startLevel(n) {
  level = n; levelScore = 0; arrows = ARROWS; targetTime = 0;
  stuck = []; balloons = []; balloonTimer = 2.5;
  applyTheme(); moveTarget(); nextShot();
  popup({ 1: 'Hit the gold!', 2: 'Mind the wind', 3: 'Moving target!', 6: 'It bobs now, too!' }[n] || 'Level ' + n, w / 2, h * .66, 7, '#fff');
}
function nextShot() {
  const m = level < 2 ? 0 : min(8, 2 + level * .6);
  wind = Math.round((random() * 2 - 1) * m * 10) / 10;
  resetAim(); setState(READY);
}
function resetAim() { aiming = false; hold = 0; aimX = w / 2 + (random() * 24 - 12) * u; aimY = h * .6; }
function moveTarget() {
  tr = max(10, 18 - level * .7) * u;
  const ax = level < 3 ? 0 : min(26, 8 + level * 2) * u, ay = level < 6 ? 0 : min(9, level * .8) * u;
  const sp = min(2.2, .7 + level * .08);
  tx = w / 2 + ax * sin(targetTime * sp); ty = h * .38 + ay * sin(targetTime * sp * 1.7);
}
function shoot() {
  aiming = false; arrows--;
  landX = rx + wind * 1.4 * u; landY = ry;
  play('shoot'); setState(FLIGHT);
}
function add(n) { score += n; levelScore += n; }
function land() {
  setState(HIT);
  let popped = false;
  balloons = balloons.filter(b => {
    if (hypot(landX - b.x, landY - b.y) >= 6.5 * u) return true;
    popped = true; burst(b.x, b.y, 22, b.color); arrows++; add(5);
    popup('+5  +1 arrow', b.x, b.y - 8 * u, 6, '#FFE58A'); play('pop');
    return false;
  });
  const d = hypot(landX - tx, landY - ty) / tr;
  if (popped && d >= .14) { popup(BALLOON, w / 2, h * .64, 11, '#FFE58A'); speak(BALLOON); }
  if (d >= 1) {
    if (!popped) {
      streak = 0; popup(TAUNT, w / 2, h * .64, 12, '#fff'); speak(TAUNT);
      if (landY > horizon) burst(landX, landY, 8, theme()[5]);
    }
    return;
  }
  const pts = d < .14 ? 10 : min(9, 10 - Math.floor(d * 10));
  stuck.push([(landX - tx) / tr, (landY - ty) / tr]);
  streak = pts >= 9 ? streak + 1 : 0;
  const mult = max(1, min(3, streak));
  add(pts * mult);
  if (pts === 10) {
    bulls++; shake = 1; burst(landX, landY, 60);
    popup('BULLSEYE!', w / 2, ty - tr - 13 * u, 11, '#FFD43B');
    popup(PRAISE, w / 2, h * .64, 14, '#FFD43B'); speak(PRAISE);
    play('bull'); navigator.vibrate?.(40);
  } else { burst(landX, landY, 10, '#E9C77B'); play('thud'); }
  popup('+' + pts + (mult > 1 ? '  x' + mult : ''), tx, ty - tr - 4 * u, 8, '#fff');
}
function afterHit() {
  if (arrows > 0) return nextShot();
  if (levelScore >= need()) {
    play('win');
    for (let i = 0; i < 4; i++) burst(w / 2 + (i * 20 - 30) * u, h * .25, 22);
    setState(CLEARED);
  } else {
    newBest = score > best;
    best = max(best, score); bestLevel = max(bestLevel, level);
    store.set('best', best); store.set('bestLevel', bestLevel);
    play('lose'); setState(OVER);
  }
}
function burst(x, y, n, color) {
  for (let i = 0; i < n; i++) {
    const a = random() * PI * 2, v = (12 + random() * 45) * u;
    particles.push({ x, y, vx: cos(a) * v, vy: sin(a) * v - 18 * u, life: .7 + random() * .7, size: (.7 + random()) * u,
      rot: random() * 6, color: color || CONFETTI[Math.floor(random() * CONFETTI.length)] });
  }
}
function popup(text, x, y, size, color) { popups.push({ text, x: max(20 * u, min(w - 20 * u, x)), y, size, color, age: 0 }); }

function update(dt) {
  time += dt; stateTime += dt; targetTime += dt;
  shake = max(0, shake - dt * 2.5);
  moveTarget();
  const want = state === FLIGHT ? .22 * min(1, stateTime / FLIGHT_TIME) : state === HIT ? .22 : aiming ? .07 * draw() : 0;
  zoom += (want - zoom) * min(1, dt * 9);
  if (aiming) hold += dt;
  // Settles during the first second, then the archer's arm gets tired.
  const sway = min(7, hold < 1 ? 3.2 - 2.1 * hold : 1.1 + max(0, hold - 2.5) * 1.3) * u;
  rx = aimX + sway * (sin(time * 2.3) * .7 + sin(time * 5.1) * .3);
  ry = aimY + sway * (cos(time * 1.9) * .7 + sin(time * 4.3) * .3);
  if (state === FLIGHT && stateTime >= FLIGHT_TIME) land();
  else if (state === HIT && stateTime > 1.1) afterHit();
  if (state === READY || state === FLIGHT) {
    balloonTimer -= dt;
    if (balloonTimer <= 0) {
      balloonTimer = 6 + random() * 5;
      balloons.push({ x: w / 2 + (random() < .5 ? -39 : 39) * u, y: horizon + 14 * u, speed: (9 + min(level, 10)) * u,
        phase: random() * 6, color: CONFETTI[1 + Math.floor(random() * 4)] });
    }
  }
  for (const b of balloons) { b.y -= b.speed * dt; b.x += sin(time * 1.5 + b.phase) * 3 * u * dt; }
  balloons = balloons.filter(b => b.y > -10 * u);
  for (const q of particles) { q.life -= dt; q.vy += 70 * u * dt; q.x += q.vx * dt; q.y += q.vy * dt; q.rot += 5 * dt; }
  particles = particles.filter(q => q.life > 0);
  for (const q of popups) q.age += dt;
  popups = popups.filter(q => q.age < 1.5);
}

// ---------- input ----------
const inside = (b, x, y) => b && x > b.x && x < b.x + b.w && y > b.y && y < b.y + b.h;
canvas.addEventListener('pointerdown', e => {
  if (pointer !== null) return;
  pointer = e.pointerId; downState = state; downX = e.clientX; downY = e.clientY;
  try { canvas.setPointerCapture(pointer); } catch { }
  if (state === READY && hypot(downX - muteBtn.x, downY - muteBtn.y) > muteBtn.r) {
    aiming = true; hold = 0; startX = aimX; startY = aimY;
  }
});
canvas.addEventListener('pointermove', e => {
  if (!aiming || e.pointerId !== pointer) return;
  aimX = max(0, min(w, startX + (e.clientX - downX) * 1.1));
  aimY = max(h * .12, min(h * .7, startY + (e.clientY - downY) * 1.1));
});
canvas.addEventListener('pointerup', e => {
  if (e.pointerId !== pointer) return;
  pointer = null; unlockAudio();
  const x = e.clientX, y = e.clientY;
  if (aiming) {
    if (hold >= .45) shoot();
    else { aiming = false; popup('Hold to draw the bow', w / 2, h * .68, 6, '#fff'); }
  } else if (hypot(x - muteBtn.x, y - muteBtn.y) <= muteBtn.r) {
    muted = !muted; store.set('muted', muted);
    if (muted) window.speechSynthesis?.cancel();
  } else if (state !== downState) return;
  else if (state === OVER && inside(shareBtn, x, y)) share();
  else if (inside(mainBtn, x, y)) {
    if (state === MENU) startGame();
    else if (state === CLEARED) startLevel(level + 1);
    else if (state === OVER) startGame();
  }
});
canvas.addEventListener('pointercancel', e => { if (e.pointerId === pointer) { pointer = null; aiming = false; } });
canvas.addEventListener('contextmenu', e => e.preventDefault());
document.addEventListener('visibilitychange', () => {
  last = 0; aiming = false; pointer = null;
  if (document.hidden) window.speechSynthesis?.cancel();
});
async function share() {
  const text = `I scored ${score} in Bullseye Archery. Can you beat me? ${PRAISE}!`, url = location.origin + location.pathname;
  try {
    if (navigator.share) await navigator.share({ title: 'Bullseye Archery', text, url });
    else { await navigator.clipboard.writeText(text + ' ' + url); popup('Copied!', w / 2, h * .3, 7, '#fff'); }
  } catch { }
}

// ---------- drawing ----------
function fill(color, alpha = 1) { c.fillStyle = color; c.globalAlpha = max(0, min(1, alpha)); }
function stroke(color, width, alpha = 1) { c.strokeStyle = color; c.lineWidth = width; c.globalAlpha = alpha; }
function line(...a) { c.beginPath(); c.moveTo(a[0], a[1]); for (let i = 2; i < a.length; i += 2) c.lineTo(a[i], a[i + 1]); c.stroke(); }
function poly(...a) { c.beginPath(); c.moveTo(a[0], a[1]); for (let i = 2; i < a.length; i += 2) c.lineTo(a[i], a[i + 1]); c.closePath(); c.fill(); }
function circle(x, y, r) { c.beginPath(); c.arc(x, y, r, 0, PI * 2); c.fill(); }
function ring(x, y, r) { c.beginPath(); c.arc(x, y, r, 0, PI * 2); c.stroke(); }
function oval(x, y, a, b) { c.beginPath(); c.ellipse(x, y, a, b, 0, 0, PI * 2); c.fill(); }
function round(x, y, ww, hh, r) {
  r = min(r, ww / 2, hh / 2);
  c.beginPath(); c.moveTo(x + r, y); c.arcTo(x + ww, y, x + ww, y + hh, r); c.arcTo(x + ww, y + hh, x, y + hh, r);
  c.arcTo(x, y + hh, x, y, r); c.arcTo(x, y, x + ww, y, r); c.closePath(); c.fill();
}
function text(s, x, y, size, color, alpha = 1, align = 'center') {
  c.font = `900 ${size * u}px Roboto, system-ui, "Noto Sans Devanagari", sans-serif`; c.textAlign = align;
  fill('#14202B', alpha * .45); c.fillText(s, x, y + size * u * .07);
  fill(color, alpha); c.fillText(s, x, y);
}

function drawScene() {
  const t = theme(), night = t === THEMES[2], sun = night ? '#F4F1DC' : '#FFF3B0';
  fill(sky); c.fillRect(-w, -h, 3 * w, h + horizon + u);
  if (night) for (let i = 0; i < 45; i++) {
    fill('#fff', .45 + .4 * sin(time * 2 + i));
    circle((i * 37 % 100) / 100 * w, (i * 53 % 89) / 100 * horizon, (.2 + i % 3 * .12) * u);
  }
  const sx = w / 2 + 30 * u;
  fill(sun, .25); circle(sx, h * .2, 10 * u); fill(sun); circle(sx, h * .2, 6.5 * u);
  for (let i = 0; i < 4; i++) {
    const x = (i * .24 * w + time * (1.2 + i * .4) * u) % (w + 50 * u) - 25 * u, y = h * (.17 + .055 * i);
    fill('#fff', night ? .12 : .7);
    c.beginPath();
    for (const [dx, dy, r] of [[0, 0, 4], [5, -2, 5], [11, 0, 4]]) { c.moveTo(x + (dx + r) * u, y + dy * u); c.arc(x + dx * u, y + dy * u, r * u, 0, PI * 2); }
    c.rect(x, y, 11 * u, 4 * u); c.fill();
  }
  fill(t[2]); c.fill(farHills); fill(t[3]); c.fill(nearHills);
  fill(grass); c.fillRect(-w, horizon, 3 * w, 2 * h);
  fill('#fff', .1); poly(w / 2 - 14 * u, horizon, w / 2 + 14 * u, horizon, w / 2 + 62 * u, h * 1.1, w / 2 - 62 * u, h * 1.1);
  for (let i = 0; i < 6 || (29 + i * 8) * u < w / 2 + 10 * u; i++) for (const s of [-1, 1]) {
    const k = min(i, 5);
    tree(w / 2 + s * (29 + i * 8 + max(0, i - 5) * 5) * u, horizon + k * k * .7 * u, (6 + k * 2.2) * u, t);
  }
}
function tree(x, y, s, t) {
  fill('#5A3B22'); c.fillRect(x - s * .08, y - s * .3, s * .16, s * .4);
  for (let i = 0; i < 3; i++) {
    const b = y - s * (.2 + i * .38), k = s * (.5 - i * .11);
    fill(t[5]); poly(x - k, b, x + k, b, x, b - s * .65);
    fill('#fff', .05 + i * .05); poly(x - k, b, x + k, b, x, b - s * .65);
  }
}
function drawTarget() {
  const g = horizon + 7 * u;
  fill('#000', .22); oval(tx, g + .25 * u, tr, 1.75 * u);
  stroke('#7A4B25', 2.2 * u); line(tx, ty, tx - tr * .75, g); line(tx, ty, tx + tr * .75, g); line(tx, ty - tr * 1.25, tx, ty);
  // the flag shows the wind
  const fy = ty - tr * 1.25, len = min(10, abs(wind) * 1.3 + 1.5) * u * (wind < 0 ? -1 : 1);
  const wave = sin(time * 7) * u * .7, droop = max(0, 4 - abs(wind)) * u;
  fill('#FF7A1A'); c.beginPath(); c.moveTo(tx, fy);
  c.quadraticCurveTo(tx + len / 2, fy + wave, tx + len, fy + 2 * u + droop);
  c.quadraticCurveTo(tx + len / 2, fy + 4 * u + wave, tx, fy + 4 * u); c.fill();
  fill('#B98544'); circle(tx, ty + .8 * u, tr * 1.09); fill('#E2B871'); circle(tx, ty, tr * 1.06);
  ['#FDFDFD', '#25303B', '#2F9BE8', '#EF4444', '#FFD43B'].forEach((col, i) => {
    const r = tr * (1 - i * .2);
    fill(col); circle(tx, ty, r);
    stroke(i === 1 ? '#fff' : '#000', .22 * u, .3); ring(tx, ty, i === 4 ? tr * .14 : r - tr * .1);
  });
  for (const [a, b] of stuck) arrow(tx + a * tr, ty + b * tr, tx + a * (tr + 2 * u), ty + b * tr + 8 * u, .55, false);
}
/** Arrow from its tip to its feathered tail; s scales the thickness. */
function arrow(tipX, tipY, tailX, tailY, s, head) {
  stroke('#6B3F1D', 1.5 * s * u); line(tipX, tipY, tailX, tailY);
  stroke('#C98B4B', .6 * s * u); line(tipX, tipY, tailX, tailY);
  const l = max(.01, hypot(tipX - tailX, tipY - tailY)), dx = (tipX - tailX) / l, dy = (tipY - tailY) / l;
  const f = min(l * .5, 7 * s * u), o = 2.4 * s * u;
  for (const k of [-1, 1]) {
    fill(k < 0 ? '#FF7A1A' : '#FFA64D');
    poly(tailX + dx * f, tailY + dy * f, tailX - dy * o * k + dx * f * .5, tailY + dx * o * k + dy * f * .5,
      tailX - dy * o * k - dx * o * .6, tailY + dx * o * k - dy * o * .6, tailX, tailY);
  }
  if (head) {
    const q = s * u; fill('#D8E1E8');
    poly(tipX + dx * 4 * q, tipY + dy * 4 * q, tipX - dy * 1.7 * q, tipY + dx * 1.7 * q, tipX + dy * 1.7 * q, tipY - dx * 1.7 * q);
  }
}
// Wind bends the path: straight towards the reticle first, drifting later.
function flight(k) {
  const drift = wind * 1.4 * u, fx = w / 2, fy = h * .8;
  return [fx + (landX - drift - fx) * k + drift * k * k, fy + (landY - fy) * k - 18 * u * k * (1 - k)];
}
function drawFlight() {
  const t = min(1, stateTime / FLIGHT_TIME), k = 1 - (1 - t) * (1 - t), k0 = max(0, k - .16 * (1.2 - t)), s = 1.1 - .6 * k;
  const [x, y] = flight(k), [x0, y0] = flight(k0), [x1, y1] = flight(max(0, k0 - .12));
  stroke('#fff', s * u, .33); line(x0, y0, x1, y1);
  arrow(x, y, x0, y0 + 3 * u, s, true);
}
function drawBalloon(b) {
  stroke('#fff', .3 * u, .6); line(b.x, b.y + 6 * u, b.x + sin(time * 2 + b.phase) * 1.5 * u, b.y + 15 * u);
  fill(b.color); oval(b.x, b.y, 5 * u, 6 * u);
  poly(b.x, b.y + 5.6 * u, b.x - 1.2 * u, b.y + 7.4 * u, b.x + 1.2 * u, b.y + 7.4 * u);
  fill('#fff', .5); circle(b.x - 1.8 * u, b.y - 2.6 * u, 1.2 * u);
}
function drawReticle() {
  const r = (8.5 - 4 * draw()) * u, col = hold >= .45 ? '#B9FF6A' : '#fff';
  for (const pass of [0, 1]) {
    stroke(pass ? col : '#000', (pass ? .7 : 1.3) * u, pass ? 1 : .6); ring(rx, ry, r);
    for (const [dx, dy] of [[1, 0], [-1, 0], [0, 1], [0, -1]]) line(rx + dx * r * .7, ry + dy * r * .7, rx + dx * r * 1.4, ry + dy * r * 1.4);
  }
  fill(col); circle(rx, ry, .6 * u);
}
function drawBow() {
  const cx = w / 2, cy = h * .8, d = draw(), ax = aiming ? rx : cx, ay = aiming ? ry : h * .4;
  c.save(); c.translate(cx, cy); c.rotate(Math.atan2(ax - cx, cy - ay));
  const half = (36 - 4 * d) * u, tip = (13 + 4 * d) * u;
  let nock = tip + d * 13 * u;
  if (state !== READY) nock += sin(stateTime * 60) * 2 * u * Math.exp(-stateTime * 7);
  stroke('#F3EDE0', .6 * u); line(-half, tip, 0, nock, half, tip);
  for (const [col, wd] of [['#5B2F14', 3.6], ['#B5692F', 1.8]]) {
    stroke(col, wd * u); c.beginPath(); c.moveTo(-half - u, tip + 1.5 * u);
    c.bezierCurveTo(-half + 3 * u, tip - 9 * u, -17 * u, -3 * u, 0, 0);
    c.bezierCurveTo(17 * u, -3 * u, half - 3 * u, tip - 9 * u, half + u, tip + 1.5 * u); c.stroke();
  }
  stroke('#2B2F38', 4.6 * u); line(-6 * u, -.3 * u, 6 * u, -.3 * u);
  stroke('#FF7A1A', .8 * u); line(-7 * u, -2 * u, -7 * u, 1.6 * u); line(7 * u, -2 * u, 7 * u, 1.6 * u);
  if (state === READY) arrow(0, nock - 30 * u, 0, nock, 1.15, true);
  c.restore();
  if (state === READY && !aiming && level === 1 && !stuck.length)
    text('Hold, drag to aim, release', cx, h * .73, 5, '#fff', .75 + .25 * sin(time * 4));
}
function drawHud() {
  const L = w / 2 - 50 * u, R = w / 2 + 50 * u, y = topInset + 4 * u;
  fill('#14202B', .42); round(L + 4 * u, y, 78 * u, 17 * u, 5 * u);
  text('LEVEL ' + level, L + 8 * u, y + 6.6 * u, 4.2, '#D6E6F2', 1, 'left');
  text(String(score), R - 22 * u, y + 7.6 * u, 6.5, '#fff', 1, 'right');
  const l = L + 8 * u, bw = 70 * u, by = y + 10.6 * u, f = min(1, levelScore / need());
  fill('#fff', .25); round(l, by, bw, 3.4 * u, 2 * u);
  if (f > 0) { fill(f >= 1 ? '#4ADE80' : '#FFD43B'); round(l, by, max(3.4 * u, bw * f), 3.4 * u, 2 * u); }
  text(levelScore + ' / ' + need(), L + 33 * u, y + 6.6 * u, 4.2, f >= 1 ? '#4ADE80' : '#FFE58A', 1, 'left');
  for (let i = 0; i < min(arrows, 12); i++) arrow(L + (7 + i * 4.6) * u, h - 15 * u, L + (7 + i * 4.6) * u, h - 5 * u, .6, true);
  if (streak > 0) text('x' + min(3, streak + 1) + ' next 9+', R - 5 * u, h - 6 * u, 4.5, '#FFD43B', 1, 'right');
  if (level > 1 && (state === READY || state === FLIGHT)) {
    const wy = y + 24 * u;
    fill('#14202B', .42); round(w / 2 - 21 * u, wy - 5 * u, 42 * u, 10 * u, 5 * u);
    text('WIND ' + abs(wind).toFixed(1), w / 2 - 17 * u, wy + 1.7 * u, 4.5, '#fff', 1, 'left');
    if (wind) {
      const s = wind < 0 ? -1 : 1, mx = w / 2 + 13 * u, k = (2 + abs(wind) * .4) * u, e = mx + s * k;
      stroke(abs(wind) > 4 ? '#FF7A5C' : '#9BE7FF', 1.1 * u);
      line(mx - s * k, wy, e, wy); line(e - s * 2 * u, wy - 2 * u, e, wy, e - s * 2 * u, wy + 2 * u);
    }
  }
}
function drawMute() {
  const x = w / 2 + 40.5 * u, y = topInset + 10 * u;
  muteBtn = { x, y, r: 7 * u };
  fill('#14202B', .42); circle(x, y, 6 * u);
  fill('#fff'); poly(x - 3.4 * u, y - 1.1 * u, x - 1.8 * u, y - 1.1 * u, x + .2 * u, y - 2.8 * u, x + .2 * u, y + 2.8 * u, x - 1.8 * u, y + 1.1 * u, x - 3.4 * u, y + 1.1 * u);
  stroke('#fff', .6 * u);
  if (muted) { line(x + 1.5 * u, y - 1.3 * u, x + 4 * u, y + 1.3 * u); line(x + 4 * u, y - 1.3 * u, x + 1.5 * u, y + 1.3 * u); }
  else for (const i of [1, 2]) { c.beginPath(); c.arc(x + .5 * u, y, i * 1.4 * u, -PI / 4, PI / 4); c.stroke(); }
}
function button(s, y, color = '#FF7A1A', dark = '#B84A00', still = false) {
  const k = still ? 1 : 1 + .025 * sin(time * 4), bw = 28 * u * k, bh = 8 * u * k;
  fill(dark); round(w / 2 - bw, y - bh + 1.5 * u, 2 * bw, 2 * bh, bh);
  fill(color); round(w / 2 - bw, y - bh, 2 * bw, 2 * bh, bh);
  text(s, w / 2, y + 2.4 * u, 7, '#fff');
  return { x: w / 2 - bw, y: y - bh, w: 2 * bw, h: 2 * bh };
}
function drawMenu() {
  text('BULLSEYE', w / 2, h * .17, 15, '#fff'); text('ARCHERY', w / 2, h * .17 + 9 * u, 7.5, '#FFD43B');
  mainBtn = button('PLAY', h * .68);
  text('Hold, drag to aim, release', w / 2, h * .68 + 18 * u, 5, '#fff');
  text('Pop balloons for extra arrows', w / 2, h * .68 + 25 * u, 5, '#fff');
  if (best) text(`Best ${best}  ·  Level ${bestLevel}`, w / 2, h * .68 + 36 * u, 5.5, '#FFD43B');
}
function panel(title, color) {
  fill('#0B141C', .55 * min(1, stateTime * 3)); c.fillRect(0, 0, w, h);
  text(title, w / 2, h * .3, 10.5, color);
}
function frame(now) {
  const dt = last ? min(.05, (now - last) / 1000) : 0;
  last = now; update(dt);
  mainBtn = shareBtn = null;
  c.lineCap = c.lineJoin = 'round';
  c.save();
  if (shake) c.translate(sin(time * 70) * shake * 1.2 * u, cos(time * 83) * shake * 1.2 * u);
  c.translate(w / 2, h * .4); c.scale(1 + zoom, 1 + zoom); c.translate(-w / 2, -h * .4);
  drawScene(); drawTarget(); balloons.forEach(drawBalloon);
  if (state === FLIGHT) drawFlight();
  for (const q of particles) {
    c.save(); c.translate(q.x, q.y); c.rotate(q.rot); fill(q.color, q.life * 2.5);
    c.fillRect(-q.size / 2, -q.size / 3, q.size, q.size * .67); c.restore();
  }
  if (aiming) drawReticle();
  c.restore();
  if (state === READY || state === FLIGHT || state === HIT) drawBow();
  if (state !== CLEARED && state !== OVER) for (const q of popups)
    text(q.text, q.x, q.y - q.age * 4 * u, q.size * (.6 + .4 * min(1, q.age * 7)), q.color, min(1, (1.5 - q.age) * 2.5));
  if (state === MENU) drawMenu(); else drawHud();
  if (state === CLEARED) {
    panel(`LEVEL ${level} CLEAR!`, '#4ADE80');
    text(levelScore + ' points', w / 2, h * .3 + 12 * u, 7, '#fff');
    mainBtn = button('NEXT LEVEL', h * .6);
  } else if (state === OVER) {
    panel(newBest ? 'NEW BEST!' : 'OUT OF ARROWS', newBest ? '#FFD43B' : '#fff');
    text(String(score), w / 2, h * .3 + 21 * u, 19, '#fff');
    text(`Level ${level}  ·  ${bulls} bullseye${bulls === 1 ? '' : 's'}`, w / 2, h * .3 + 31 * u, 5.5, '#D6E6F2');
    if (!newBest) text('Best ' + best, w / 2, h * .3 + 39 * u, 5.5, '#FFD43B');
    mainBtn = button('PLAY AGAIN', h * .63);
    shareBtn = button('SHARE', h * .63 + 21 * u, '#2F9BE8', '#1B639A', true);
  }
  drawMute(); c.globalAlpha = 1;
  requestAnimationFrame(frame);
}
addEventListener('resize', resize);
resize();
requestAnimationFrame(frame);
