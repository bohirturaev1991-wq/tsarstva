// «Царства древности» — 3D-морское сражение (Three.js)
import * as THREE from "three";

const $ = (id) => document.getElementById(id);
let renderer = null;
const EDGE = 370;

export function runNaval(cfg) {
  return new Promise((resolve) => new Naval(cfg, resolve));
}

const turnTo = (a, b, max) => {
  let d = b - a;
  while (d > Math.PI) d -= Math.PI * 2;
  while (d < -Math.PI) d += Math.PI * 2;
  return a + Math.max(-max, Math.min(max, d));
};
const angDiff = (a, b) => { let d = b - a; while (d > Math.PI) d -= Math.PI * 2; while (d < -Math.PI) d += Math.PI * 2; return Math.abs(d); };

class Naval {
  constructor(cfg, done) {
    this.cfg = cfg; this.done = done;
    this.prevScreen = [...document.querySelectorAll(".screen.on")].map((s) => s.id);
    document.querySelectorAll(".screen").forEach((s) => s.classList.toggle("on", s.id === "battle"));
    this.pSide = cfg.player === "a" ? cfg.a : cfg.d;
    this.eSide = cfg.player === "a" ? cfg.d : cfg.a;
    this.colors = [this.pSide.color, this.eSide.color];
    const c0 = new THREE.Color(this.colors[0]), c1 = new THREE.Color(this.colors[1]);
    if (Math.abs(c0.r - c1.r) + Math.abs(c0.g - c1.g) + Math.abs(c0.b - c1.b) < 0.6) this.colors[1] = c0.r + c0.g + c0.b > 2 ? "#c0392b" : "#eeeeee";
    this.t = 0; this.speed = 1; this.paused = false; this.phase = "deploy";
    this.keys = {}; this.arrows = []; this.markers = [];
    this.setupRenderer();
    this.setupScene();
    this.setupShips();
    this.setupUI();
    this.bindInput();
    this.last = performance.now();
    this.loop = this.loop.bind(this);
    this.raf = requestAnimationFrame(this.loop);
  }

  wave(x, z, t) {
    return 0.55 * Math.sin(x * 0.045 + t * 1.1) + 0.35 * Math.sin(z * 0.06 + t * 0.8) + 0.2 * Math.sin((x + z) * 0.1 + t * 1.6);
  }

  setupRenderer() {
    if (!renderer) { renderer = new THREE.WebGLRenderer({ antialias: true }); renderer.setPixelRatio(Math.min(window.devicePixelRatio, 2)); }
    renderer.setSize(window.innerWidth, window.innerHeight);
    $("battle").prepend(renderer.domElement);
    this.canvas = renderer.domElement;
  }

  setupScene() {
    const sc = (this.scene = new THREE.Scene());
    const sky = 0xa8cbe6;
    sc.background = new THREE.Color(sky);
    sc.fog = new THREE.Fog(sky, 420, 1200);
    sc.add(new THREE.HemisphereLight(0xeaf4ff, 0x30506a, 1.0));
    const sun = new THREE.DirectionalLight(0xfff0d0, 1.5);
    sun.position.set(-150, 260, 200);
    sc.add(sun);
    this.camera = new THREE.PerspectiveCamera(55, window.innerWidth / window.innerHeight, 1, 3000);
    this.cam = { x: 0, z: 40, dist: 220, yaw: 0, pitch: 0.55 };
    const g = new THREE.PlaneGeometry(1800, 1800, 110, 110).rotateX(-Math.PI / 2);
    this.waterGeo = g;
    this.water = new THREE.Mesh(g, new THREE.MeshPhongMaterial({ color: 0x2b6f8e, specular: 0xa8d8e8, shininess: 70, flatShading: true }));
    sc.add(this.water);
    // далёкие острова
    for (const [x, z, r, h] of [[420, -520, 90, 40], [-560, -380, 120, 55], [600, 300, 70, 30]]) {
      const isl = new THREE.Mesh(new THREE.ConeGeometry(r, h, 9), new THREE.MeshLambertMaterial({ color: 0x7a8a55, flatShading: true }));
      isl.position.set(x, h / 2 - 6, z);
      sc.add(isl);
    }
    this.plane = new THREE.Plane(new THREE.Vector3(0, 1, 0), 0);
  }

  buildMesh(sh, color) {
    const g = new THREE.Group();
    const L = sh.len, Wd = sh.width;
    const shape = new THREE.Shape();
    shape.moveTo(-Wd / 2, L / 2);
    shape.lineTo(Wd / 2, L / 2);
    shape.lineTo(Wd / 2, -(L / 2 - L * 0.22));
    shape.lineTo(0, -L / 2);
    shape.lineTo(-Wd / 2, -(L / 2 - L * 0.22));
    shape.closePath();
    const hullGeo = new THREE.ExtrudeGeometry(shape, { depth: 1.7, bevelEnabled: false }).rotateX(-Math.PI / 2).translate(0, -0.6, 0);
    const wood = new THREE.MeshLambertMaterial({ color: 0x5b3a1e });
    g.add(new THREE.Mesh(hullGeo, wood));
    const deck = new THREE.Mesh(new THREE.BoxGeometry(Wd * 0.8, 0.12, L * 0.72), new THREE.MeshLambertMaterial({ color: 0x9c7a4c }));
    deck.position.set(0, 1.12, -L * 0.04); g.add(deck);
    const stripe = new THREE.Mesh(new THREE.BoxGeometry(Wd + 0.05, 0.25, L * 0.7), new THREE.MeshLambertMaterial({ color: new THREE.Color(color).multiplyScalar(0.7) }));
    stripe.position.set(0, 0.85, -L * 0.05); g.add(stripe);
    const stern = new THREE.Mesh(new THREE.BoxGeometry(0.35, 2.6, 0.5), wood);
    stern.position.set(0, 2.0, -L / 2 + 0.2); stern.rotation.x = -0.35; g.add(stern);
    if (sh.ram > 0) {
      const ram = new THREE.Mesh(new THREE.ConeGeometry(0.38, 1.8, 6).rotateX(Math.PI / 2), new THREE.MeshLambertMaterial({ color: 0xb08d3c }));
      ram.position.set(0, 0.0, L / 2 + 0.7); g.add(ram);
    }
    const mastH = sh.sail ? L * 0.8 : L * 0.55;
    const mast = new THREE.Mesh(new THREE.CylinderGeometry(0.13, 0.17, mastH, 6), wood);
    mast.position.set(0, 1 + mastH / 2, L * 0.05); g.add(mast);
    const sailMat = new THREE.MeshLambertMaterial({ color, side: THREE.DoubleSide });
    const sw = Wd * (sh.sail ? 2.1 : 1.7), shh = mastH * (sh.sail ? 0.7 : 0.6);
    const sail = new THREE.Mesh(new THREE.PlaneGeometry(sw, shh, 4, 2), sailMat);
    sail.position.set(0, 1 + mastH - shh / 2 - 0.3, L * 0.05 + 0.25); g.add(sail);
    const yard = new THREE.Mesh(new THREE.CylinderGeometry(0.08, 0.08, sw * 1.05, 5).rotateZ(Math.PI / 2), wood);
    yard.position.set(0, 1 + mastH - 0.3, L * 0.05 + 0.25); g.add(yard);
    // вёсла
    const oars = [];
    if (!sh.sail) {
      const n = Math.max(4, Math.floor(L / 1.5));
      const oarGeo = new THREE.BoxGeometry(3.4, 0.08, 0.14).translate(1.7, 0, 0);
      const oarMat = new THREE.MeshLambertMaterial({ color: 0x8a6a3c });
      for (const side of [-1, 1]) for (let i = 0; i < n; i++) {
        const piv = new THREE.Object3D();
        piv.position.set((side * Wd) / 2, 0.7, -L * 0.33 + (i / (n - 1)) * L * 0.6);
        const oar = new THREE.Mesh(oarGeo, oarMat);
        oar.rotation.z = -0.45;
        if (side < 0) { oar.rotation.y = Math.PI; }
        piv.add(oar); g.add(piv);
        oars.push({ piv, side, i });
      }
    }
    // команда на палубе
    const crew = [];
    const m = Math.max(4, Math.min(14, Math.round(sh.crew0 / 10)));
    const cg = new THREE.BoxGeometry(0.45, 1.1, 0.35).translate(0, 0.55, 0);
    const cm = new THREE.MeshLambertMaterial({ color });
    for (let i = 0; i < m; i++) {
      const b = new THREE.Mesh(cg, cm);
      b.position.set((i % 2 ? 1 : -1) * Wd * 0.22, 1.2, -L * 0.28 + Math.floor(i / 2) * ((L * 0.56) / Math.ceil(m / 2)));
      g.add(b); crew.push(b);
    }
    const ring = new THREE.Mesh(new THREE.RingGeometry(L * 0.62, L * 0.62 + 0.7, 32).rotateX(-Math.PI / 2), new THREE.MeshBasicMaterial({ color: 0xffffff, transparent: true, opacity: 0.8 }));
    ring.position.y = 0.4; ring.visible = false;
    this.scene.add(ring);
    this.scene.add(g);
    return { g, oars, crew, sailMat, ring };
  }

  setupShips() {
    this.ships = [];
    [this.pSide, this.eSide].forEach((side, si) => {
      const list = side.ships.map((src, idx) => ({ src, idx })).filter((x) => x.src.hp > 0);
      const perRow = list.length > 14 ? 10 : 7; // большой флот — в два ряда
      list.forEach(({ src, idx }, k) => {
        const row = Math.floor(k / perRow), inRow = Math.min(perRow, list.length - row * perRow), col = k % perRow;
        const sh = {
          side: si, idx, name: src.name, len: src.len, width: src.len * 0.2 + 0.9,
          hull: src.hp, hull0: src.hull, crew0: src.crew, crew: src.crew * (0.55 + 0.45 * (src.hp / src.hull)),
          maxV: src.spd, ram: src.ram, board: src.board, rng: src.rng || 0, range: src.range || 0, sail: !!src.sail,
          x: (col - (inRow - 1) / 2) * 22, z: (si === 0 ? 1 : -1) * (130 + row * 30), dir: si === 0 ? Math.PI : 0, v: 0,
          order: null, grap: null, ramCD: 0, backT: 0, aiT: Math.random(), fireT: 0, routing: false, sinking: false, sinkT: 0, captured: false, gone: false, sel: false,
          phase: Math.random() * 6,
        };
        sh.m = this.buildMesh(sh, this.colors[si]);
        this.ships.push(sh);
      });
    });
    this.arrowMesh = new THREE.InstancedMesh(new THREE.BoxGeometry(0.06, 0.06, 1.2), new THREE.MeshBasicMaterial({ color: 0x2b1d0e }), 600);
    this.arrowMesh.frustumCulled = false;
    const d = new THREE.Object3D(); d.scale.setScalar(0); d.updateMatrix();
    for (let i = 0; i < 600; i++) this.arrowMesh.setMatrixAt(i, d.matrix);
    this.scene.add(this.arrowMesh);
    this.hull0 = [0, 1].map((s) => this.ships.filter((x) => x.side === s).reduce((t, x) => t + x.hull0, 0));
  }

  active(s) { return !s.gone && !s.sinking && !s.captured && !s.routing; }
  local(s, x, z) { const dx = x - s.x, dz = z - s.z, sn = Math.sin(s.dir), c = Math.cos(s.dir); return [dx * c - dz * sn, dx * sn + dz * c]; }

  // ---------- интерфейс ----------
  setupUI() {
    $("bTop").innerHTML = `<span class="ttl">⚓ ${this.cfg.title}</span>
      <span style="color:${this.colors[0]}">■</span> ${this.pSide.name}
      <div id="bBal"><div id="bBalA" style="background:${this.colors[0]};width:50%"></div><div style="background:${this.colors[1]};flex:1"></div></div>
      ${this.eSide.name} <span style="color:${this.colors[1]}">■</span>
      <span style="flex:1"></span>
      <button data-sp="0">⏸</button><button data-sp="1">1×</button><button data-sp="2">2×</button><button data-sp="4">4×</button>
      <button id="bRetreat" class="danger">Отступить</button>`;
    $("bTop").querySelectorAll("[data-sp]").forEach((b) => (b.onclick = () => { const v = +b.dataset.sp; if (v === 0) this.paused = !this.paused; else { this.speed = v; this.paused = false; } }));
    $("bRetreat").onclick = () => { if (this.phase !== "end") this.finish(1, true); };
    $("bHelp").innerHTML = "ЛКМ — выбрать корабль (рамкой — несколько)<br>Щелчок по врагу — таранить · ПКМ по воде — плыть<br>Таран в борт — самый сильный удар<br>Сцепившиеся корабли идут на абордаж<br>WASD — камера · колесо — приблизить · Q/E — поворот<br>Пробел — пауза";
    $("bMsg").style.display = "block";
    $("bMsg").innerHTML = `<b>Построение.</b> Расставьте корабли (выделите и щёлкните правой кнопкой).<br><button class="primary" id="bGo" style="margin-top:6px">⚓ В бой!</button>`;
    $("bGo").onclick = () => { this.phase = "fight"; $("bMsg").style.display = "none"; };
    this.labels = new Map(); this.cards = new Map();
    $("bLabels").innerHTML = ""; $("bCards").innerHTML = "";
    for (const s of this.ships) {
      const el = document.createElement("div");
      el.className = "ul"; el.style.background = this.colors[s.side];
      $("bLabels").appendChild(el); this.labels.set(s, el);
      if (s.side !== 0) continue;
      const c = document.createElement("div");
      c.className = "uc";
      c.innerHTML = `<div class="ic">⛵</div><div class="nm">${s.name}</div><div class="bars"><span class="bar"><i></i></span><span class="bar mor"><i></i></span></div>`;
      c.title = "Зелёная полоса — корпус, жёлтая — экипаж";
      c.onclick = (e) => { if (!e.shiftKey) this.ships.forEach((x) => (x.sel = false)); s.sel = true; };
      c.ondblclick = () => { this.cam.x = s.x; this.cam.z = s.z + 40; };
      $("bCards").appendChild(c); this.cards.set(s, c);
    }
  }

  bindInput() {
    const cv = this.canvas;
    this.h = {
      kd: (e) => {
        this.keys[e.code] = true;
        if (e.code === "Space") { this.paused = !this.paused; e.preventDefault(); }
        if (e.code === "KeyA" && (e.ctrlKey || e.metaKey)) { e.preventDefault(); this.ships.forEach((s) => (s.sel = s.side === 0 && this.active(s))); }
        if (e.code === "Escape") this.ships.forEach((s) => (s.sel = false));
      },
      ku: (e) => { this.keys[e.code] = false; },
      md: (e) => { this.mouse = { b: e.button, x: e.clientX, y: e.clientY, moved: false, yaw: this.cam.yaw, pitch: this.cam.pitch }; },
      mm: (e) => {
        const m = this.mouse;
        if (!m) { this.aim = e.target === cv ? this.aimAt(e) : null; cv.style.cursor = this.aim ? "crosshair" : ""; return; }
        const dx = e.clientX - m.x, dy = e.clientY - m.y;
        if (Math.abs(dx) + Math.abs(dy) > 6) m.moved = true;
        if (!m.moved) return;
        if (m.b === 2 || m.b === 1) { this.cam.yaw = m.yaw - dx * 0.006; this.cam.pitch = Math.min(1.45, Math.max(0.2, m.pitch + dy * 0.004)); }
        if (m.b === 0) {
          const sb = $("selbox");
          sb.style.display = "block";
          sb.style.left = Math.min(m.x, e.clientX) + "px"; sb.style.top = Math.min(m.y, e.clientY) + "px";
          sb.style.width = Math.abs(dx) + "px"; sb.style.height = Math.abs(dy) + "px";
        }
      },
      mu: (e) => {
        const m = this.mouse; this.mouse = null;
        if (!m) return;
        $("selbox").style.display = "none";
        if (e.target !== cv && !m.moved) return;
        if (m.b === 0) {
          if (m.moved) {
            const x1 = Math.min(m.x, e.clientX), x2 = Math.max(m.x, e.clientX), y1 = Math.min(m.y, e.clientY), y2 = Math.max(m.y, e.clientY);
            if (!e.shiftKey) this.ships.forEach((s) => (s.sel = false));
            for (const s of this.ships) {
              if (s.side !== 0 || !this.active(s)) continue;
              const p = this.screen(s.x, 1, s.z);
              if (p && p.x >= x1 && p.x <= x2 && p.y >= y1 && p.y <= y2) s.sel = true;
            }
          } else this.leftClick(e);
        } else if (m.b === 2 && !m.moved) this.rightClick(e);
      },
      wh: (e) => { e.preventDefault(); this.cam.dist = Math.min(560, Math.max(30, this.cam.dist * (e.deltaY > 0 ? 1.12 : 0.89))); },
      cm: (e) => e.preventDefault(),
      rs: () => { renderer.setSize(window.innerWidth, window.innerHeight); this.camera.aspect = window.innerWidth / window.innerHeight; this.camera.updateProjectionMatrix(); },
    };
    window.addEventListener("keydown", this.h.kd);
    window.addEventListener("keyup", this.h.ku);
    cv.addEventListener("mousedown", this.h.md);
    window.addEventListener("mousemove", this.h.mm);
    window.addEventListener("mouseup", this.h.mu);
    cv.addEventListener("wheel", this.h.wh, { passive: false });
    cv.addEventListener("contextmenu", this.h.cm);
    window.addEventListener("resize", this.h.rs);
  }
  unbind() {
    window.removeEventListener("keydown", this.h.kd);
    window.removeEventListener("keyup", this.h.ku);
    this.canvas.removeEventListener("mousedown", this.h.md);
    window.removeEventListener("mousemove", this.h.mm);
    window.removeEventListener("mouseup", this.h.mu);
    this.canvas.removeEventListener("wheel", this.h.wh);
    this.canvas.removeEventListener("contextmenu", this.h.cm);
    window.removeEventListener("resize", this.h.rs);
  }
  waterPoint(e) {
    const r = this.canvas.getBoundingClientRect();
    const v = new THREE.Vector2(((e.clientX - r.left) / r.width) * 2 - 1, -((e.clientY - r.top) / r.height) * 2 + 1);
    const rc = new THREE.Raycaster();
    rc.setFromCamera(v, this.camera);
    const p = new THREE.Vector3();
    return rc.ray.intersectPlane(this.plane, p) ? p : null;
  }
  shipAt(p, side) {
    let best = null, bd = 1e9;
    for (const s of this.ships) {
      if (s.gone || s.sinking || (side !== undefined && s.side !== side)) continue;
      const [lx, lz] = this.local(s, p.x, p.z);
      if (Math.abs(lx) < s.width / 2 + 4 && Math.abs(lz) < s.len / 2 + 4) { const d = Math.hypot(lx, lz); if (d < bd) { bd = d; best = s; } }
    }
    return best;
  }
  // Враг под мышкой: по подписи, по самому отряду или рядом с ним
  aimAt(e) {
    if (this.phase !== "fight" || !this.ships.some((u) => u.sel && this.active(u))) return null;
    let best = null, bd = 1e9;
    for (const u of this.ships) {
      if (u.side !== 1 || !this.active(u)) continue;
      const el = this.labels.get(u), p = this.screen(u.x, 1, u.z);
      if (el && el.style.display !== "none") {
        const lx = Math.abs(e.clientX - parseFloat(el.style.left)), ly = parseFloat(el.style.top) - e.clientY;
        if (lx < 42 && ly > -6 && ly < 28 && lx * 0.3 < bd) { bd = lx * 0.3; best = u; }
      }
      if (p) { const d = Math.hypot(p.x - e.clientX, p.y - e.clientY); if (d < 34 && d < bd) { bd = d; best = u; } }
    }
    if (best) return best;
    const g = this.waterPoint(e), u = g && this.shipAt(g, 1);
    return u && this.active(u) ? u : null;
  }
  orderAttack(enemy) {
    for (const u of this.ships) if (u.sel && this.active(u)) u.order = { type: "attack", target: enemy };
    this.marker(enemy.x, enemy.z, 0xff4444);
  }
  leftClick(e) {
    const p = this.waterPoint(e);
    if (!p) return;
    const s = this.shipAt(p, 0), foe = s && this.active(s) ? null : this.aimAt(e);
    if (foe) { this.orderAttack(foe); return; }
    if (!e.shiftKey) this.ships.forEach((x) => (x.sel = false));
    if (s && this.active(s)) s.sel = e.shiftKey ? !s.sel : true;
  }
  rightClick(e) {
    const foe = this.aimAt(e);
    if (foe) { this.orderAttack(foe); return; }
    const p = this.waterPoint(e);
    if (!p) return;
    const sel = this.ships.filter((s) => s.sel && this.active(s));
    if (!sel.length) return;
    const cx = sel.reduce((t, s) => t + s.x, 0) / sel.length, cz = sel.reduce((t, s) => t + s.z, 0) / sel.length;
    for (const s of sel) {
      let tx = p.x + (sel.length > 1 ? s.x - cx : 0), tz = p.z + (sel.length > 1 ? s.z - cz : 0);
      if (this.phase === "deploy") tz = Math.max(tz, 50);
      s.order = { type: "move", x: tx, z: tz };
    }
    this.marker(p.x, this.phase === "deploy" ? Math.max(p.z, 50) : p.z, 0x66ff66);
  }
  marker(x, z, color) {
    const m = new THREE.Mesh(new THREE.ConeGeometry(1.6, 4.5, 8).rotateX(Math.PI), new THREE.MeshBasicMaterial({ color, transparent: true }));
    m.position.set(x, 3.5, z);
    this.scene.add(m);
    this.markers.push({ m, t: 1.2 });
  }
  screen(x, y, z) {
    const v = new THREE.Vector3(x, y, z).project(this.camera);
    if (v.z > 1) return null;
    return { x: (v.x * 0.5 + 0.5) * window.innerWidth, y: (-v.y * 0.5 + 0.5) * window.innerHeight };
  }

  // ---------- симуляция ----------
  loop(now) {
    if (this.closed) return;
    const dt = Math.min(0.05, (now - this.last) / 1000);
    this.last = now;
    this.updateCamera(dt);
    if (!this.paused && this.phase !== "end") for (let i = 0; i < this.speed; i++) this.step(dt);
    this.render(dt);
    this.raf = requestAnimationFrame(this.loop);
  }
  updateCamera(dt) {
    const c = this.cam, k = this.keys, sp = c.dist * 1.2 * dt;
    const fx = -Math.sin(c.yaw), fz = -Math.cos(c.yaw);
    if (k.KeyW || k.ArrowUp) { c.x += fx * sp; c.z += fz * sp; }
    if (k.KeyS || k.ArrowDown) { c.x -= fx * sp; c.z -= fz * sp; }
    if ((k.KeyA && !k.ControlLeft) || k.ArrowLeft) { c.x += fz * sp; c.z -= fx * sp; }
    if (k.KeyD || k.ArrowRight) { c.x -= fz * sp; c.z += fx * sp; }
    if (k.KeyQ) c.yaw += 1.4 * dt;
    if (k.KeyE) c.yaw -= 1.4 * dt;
    c.x = Math.max(-500, Math.min(500, c.x)); c.z = Math.max(-500, Math.min(500, c.z));
    this.camera.position.set(c.x + Math.sin(c.yaw) * Math.cos(c.pitch) * c.dist, Math.max(6, Math.sin(c.pitch) * c.dist), c.z + Math.cos(c.yaw) * Math.cos(c.pitch) * c.dist);
    this.camera.lookAt(c.x, 0, c.z);
  }

  step(dt) {
    this.t += dt;
    const S = this.ships, fight = this.phase === "fight";
    if (fight) this.ai(dt);
    for (const s of S) {
      if (s.gone) continue;
      if (s.sinking) { s.sinkT += dt; if (s.sinkT > 6) { s.gone = true; this.scene.remove(s.m.g); s.m.ring.visible = false; } continue; }
      if (s.captured) { s.v *= 1 - dt; continue; }
      s.ramCD -= dt; s.backT -= dt;
      let px = null, pz = null, tv = 0;
      if (s.routing) { px = s.x; pz = s.side === 0 ? 600 : -600; tv = s.maxV; }
      else if (s.grap) { tv = 0; }
      else if (s.backT > 0) { tv = -2.5; }
      else if (s.order && s.order.type === "move") {
        const d = Math.hypot(s.order.x - s.x, s.order.z - s.z);
        if (d < 5) s.order = null; else { px = s.order.x; pz = s.order.z; tv = Math.min(s.maxV, 1.5 + d * 0.25); }
      } else if (s.order && s.order.type === "attack") {
        const t = s.order.target;
        if (!this.active(t) && !(t.routing && !t.gone)) s.order = null;
        else {
          const d = Math.hypot(t.x - s.x, t.z - s.z);
          const shooter = s.rng > 0 && s.ram <= 2;
          if (shooter && d < s.range * 0.8) { px = t.x; pz = t.z; tv = 0.5; }
          else {
            const lead = d / Math.max(4, s.maxV);
            px = t.x + Math.sin(t.dir) * t.v * lead * 0.8; pz = t.z + Math.cos(t.dir) * t.v * lead * 0.8;
            tv = s.maxV;
          }
        }
      }
      if (px !== null) {
        const want = Math.atan2(px - s.x, pz - s.z);
        const rate = (0.35 + 0.05 * s.maxV) * (Math.abs(s.v) > 1 ? 1 : 0.6);
        s.dir = turnTo(s.dir, want, rate * dt);
        if (angDiff(s.dir, want) > 1.2 && tv > 0) tv = Math.min(tv, s.maxV * 0.4);
      }
      s.v += Math.max(-4 * dt, Math.min(2.2 * dt, tv - s.v));
      s.x += Math.sin(s.dir) * s.v * dt; s.z += Math.cos(s.dir) * s.v * dt;
      if (s.routing && (Math.abs(s.x) > EDGE || Math.abs(s.z) > EDGE)) { s.gone = true; s.escaped = true; this.scene.remove(s.m.g); s.m.ring.visible = false; continue; }
      if (!s.routing) { s.x = Math.max(-EDGE, Math.min(EDGE, s.x)); s.z = Math.max(-EDGE, Math.min(EDGE, s.z)); }
    }
    // столкновения, таран, абордаж
    for (let i = 0; i < S.length; i++) for (let j = 0; j < S.length; j++) {
      if (i === j) continue;
      const a = S[i], b = S[j];
      if (a.gone || b.gone || a.sinking || b.sinking) continue;
      const d = Math.hypot(a.x - b.x, a.z - b.z);
      if (d > (a.len + b.len) * 0.6) continue;
      if (fight && a.side !== b.side && !a.captured && !b.captured && !a.routing) {
        const bx = a.x + Math.sin(a.dir) * (a.len / 2 + 0.6), bz = a.z + Math.cos(a.dir) * (a.len / 2 + 0.6);
        const [lx, lz] = this.local(b, bx, bz);
        if (Math.abs(lx) < b.width / 2 + 0.6 && Math.abs(lz) < b.len / 2 + 0.3 && a.ramCD <= 0) {
          const ang = Math.abs(Math.sin(a.dir - b.dir));
          if (a.ram > 0 && a.v > 2.5) {
            const dmg = a.ram * a.v * (0.45 + 1.4 * ang) * 1.4;
            b.hull -= dmg; a.hull -= dmg * 0.1; b.crew -= dmg * 0.15;
            b.v *= 0.4; a.v = 0.3; a.ramCD = 4;
            this.splash(bx, bz, dmg);
          }
          a.ramCD = Math.max(a.ramCD, 1.5);
          if (!a.grap && !b.grap && b.hull > 0 && (a.board >= 6 || a.ram === 0 || Math.random() < 0.35)) { a.grap = b; b.grap = a; a.v = 0; b.v = 0; }
          else if (!a.grap) a.backT = 2;
        }
      }
      // раздвигаем
      const min = (a.width + b.width) * 0.55 + (a.grap === b ? 0 : 1.5);
      const [lx2, lz2] = this.local(a, b.x, b.z);
      if (Math.abs(lx2) < min && Math.abs(lz2) < (a.len + b.len) * 0.45 && a.grap !== b) {
        const dx = b.x - a.x, dz = b.z - a.z, dd = d || 0.1, push = 3 * dt;
        b.x += (dx / dd) * push; b.z += (dz / dd) * push;
      }
    }
    if (!fight) return;
    // абордаж
    for (const a of S) {
      const b = a.grap;
      if (!b || a.side > b.side) continue;
      if (a.gone || b.gone || a.sinking || b.sinking || a.captured || b.captured) { a.grap = null; b.grap = null; continue; }
      const mx = (a.x + b.x) / 2, mz = (a.z + b.z) / 2, want = (a.width + b.width) / 2 + 0.4;
      const dx = b.x - a.x, dz = b.z - a.z, dd = Math.hypot(dx, dz) || 0.1;
      if (dd > want) { a.x += (dx / dd) * 2 * dt; a.z += (dz / dd) * 2 * dt; b.x -= (dx / dd) * 2 * dt; b.z -= (dz / dd) * 2 * dt; }
      void mx; void mz;
      const ka = 0.035 * a.crew * a.board / (a.board + b.board), kb = 0.035 * b.crew * b.board / (a.board + b.board);
      b.crew -= ka * dt; a.crew -= kb * dt;
      for (const [x, y] of [[a, b], [b, a]]) if (x.crew <= x.crew0 * 0.08) { x.captured = true; x.crew = 0; x.sel = false; x.order = null; x.sailColor = this.colors[y.side]; x.m.sailMat.color.set(this.colors[y.side]); a.grap = null; b.grap = null; }
    }
    // стрелки
    for (const s of S) {
      if (!this.active(s) || s.rng <= 0 || s.grap) continue;
      let t = null, bd = s.range;
      for (const o of S) { if (o.side === s.side || !this.active(o) && !o.routing || o.gone || o.sinking || o.captured) continue; const d = Math.hypot(o.x - s.x, o.z - s.z); if (d < bd) { bd = d; t = o; } }
      if (!t) continue;
      const k = 0.028 * s.rng * Math.min(s.crew, 120) / 10;
      t.crew -= k * dt; t.hull -= 0.03 * s.rng * dt;
      s.fireT -= dt;
      if (s.fireT <= 0) { s.fireT = 0.35; this.volley(s, t); }
    }
    // состояние
    for (const s of S) {
      if (s.gone || s.sinking || s.captured) continue;
      if (s.hull <= 0) {
        s.sinking = true; s.sel = false;
        if (s.grap) { s.grap.grap = null; s.grap = null; }
        continue;
      }
      if (s.crew < 0) s.crew = 0;
      if (!s.routing && !s.grap && (s.crew < s.crew0 * 0.3 || s.hull < s.hull0 * 0.25)) { s.routing = true; s.order = null; s.sel = false; }
    }
    const act = [0, 1].map((side) => S.some((s) => s.side === side && this.active(s)));
    if (!act[0] || !act[1]) { this.endT = (this.endT || 0) + dt; if (this.endT > 2) this.finish(act[0] ? 0 : 1); }
  }

  ai(dt) {
    for (const s of this.ships) {
      if (s.side !== 1 || !this.active(s) || s.grap) continue;
      s.aiT -= dt;
      if (s.aiT > 0) continue;
      s.aiT = 0.8 + Math.random() * 0.4;
      if (s.order && s.order.type === "attack" && this.active(s.order.target) && Math.random() < 0.75) continue;
      let best = null, bs = -1e9;
      for (const o of this.ships) {
        if (o.side !== 0 || !this.active(o)) continue;
        let sc = -Math.hypot(o.x - s.x, o.z - s.z);
        if (o.grap) sc += s.ram > 6 ? 40 : -20;
        if (o.hull < o.hull0 * 0.5) sc += 20;
        if (sc > bs) { bs = sc; best = o; }
      }
      if (best) s.order = { type: "attack", target: best };
    }
  }

  splash(x, z, power) {
    const n = Math.min(14, 4 + Math.floor(power / 20));
    for (let i = 0; i < n; i++) {
      const m = new THREE.Mesh(new THREE.SphereGeometry(0.4 + Math.random() * 0.5, 5, 4), new THREE.MeshBasicMaterial({ color: 0xe8f4ff, transparent: true }));
      m.position.set(x + (Math.random() - 0.5) * 3, 0.5, z + (Math.random() - 0.5) * 3);
      m.userData.v = [(Math.random() - 0.5) * 6, 5 + Math.random() * 6, (Math.random() - 0.5) * 6];
      this.scene.add(m);
      this.markers.push({ m, t: 1.1, splash: true });
    }
  }
  volley(s, t) {
    for (let i = 0; i < 3; i++) {
      const sx = s.x + (Math.random() - 0.5) * s.width, sz = s.z + (Math.random() - 0.5) * s.len * 0.6;
      const ex = t.x + (Math.random() - 0.5) * t.width * 2, ez = t.z + (Math.random() - 0.5) * t.len;
      const d = Math.hypot(ex - sx, ez - sz);
      if (this.arrows.length > 590) this.arrows.shift();
      this.arrows.push({ sx, sy: 2.5, sz, ex, ey: 1.5, ez, t: 0, T: 0.4 + d / 90, h: d * 0.22 });
    }
  }

  render(dt) {
    const runDt = this.paused || this.phase === "end" ? 0 : dt * this.speed;
    this.wt = (this.wt || 0) + dt;
    const wt = this.wt;
    // волны
    const pos = this.waterGeo.attributes.position;
    for (let i = 0; i < pos.count; i++) pos.setY(i, this.wave(pos.getX(i), pos.getZ(i), wt));
    pos.needsUpdate = true;
    for (const s of this.ships) {
      const m = s.m;
      if (s.gone) { m.ring.visible = false; this.labels.get(s).style.display = "none"; this.updateCard(s); continue; }
      const y = this.wave(s.x, s.z, wt) * 0.6 - (s.sinking ? s.sinkT * 0.9 : 0);
      m.g.position.set(s.x, y, s.z);
      m.g.rotation.set(Math.sin(wt * 0.9 + s.phase) * 0.03 + (s.sinking ? s.sinkT * 0.06 : 0), s.dir, Math.sin(wt * 1.2 + s.phase) * 0.04 + (s.sinking ? s.sinkT * 0.12 : 0), "YXZ");
      const rowing = Math.abs(s.v) > 0.6 && !s.captured && !s.sinking;
      for (const o of m.oars) o.piv.rotation.y = rowing ? Math.sin(wt * 4.5 + o.i * 0.15) * 0.35 * o.side : 0;
      const vis = Math.ceil((m.crew.length * Math.max(0, s.crew)) / s.crew0);
      m.crew.forEach((c, i) => (c.visible = i < vis));
      m.ring.visible = !!s.sel; m.ring.position.set(s.x, 0.4, s.z);
      const el = this.labels.get(s);
      const p = this.screen(s.x, y + s.len * 0.75, s.z);
      if (p) {
        el.style.display = "block"; el.style.left = p.x + "px"; el.style.top = p.y + "px";
        const st = s.sinking ? " · тонет" : s.captured ? " · захвачен" : s.routing ? " · бежит" : s.grap ? " · абордаж" : "";
        el.textContent = `⛵ ${Math.max(0, Math.round((100 * s.hull) / s.hull0))}% · ${Math.round(Math.max(0, s.crew))}${st}`;
        el.classList.toggle("aim", this.aim === s && this.active(s));
        el.classList.toggle("tgt", this.active(s) && this.ships.some((x) => x.sel && x.order && x.order.type === "attack" && x.order.target === s));
        el.classList.toggle("sel", !!s.sel); el.classList.toggle("rout", s.routing || s.sinking || s.captured);
      } else el.style.display = "none";
      this.updateCard(s);
    }
    // стрелы
    const d = this.dummy || (this.dummy = new THREE.Object3D());
    this.arrows = this.arrows.filter((a) => (a.t += runDt) < a.T);
    let ai = 0;
    for (const a of this.arrows) {
      const f = a.t / a.T, f2 = Math.min(1, f + 0.03);
      const P = (q) => [a.sx + (a.ex - a.sx) * q, a.sy + (a.ey - a.sy) * q + a.h * 4 * q * (1 - q), a.sz + (a.ez - a.sz) * q];
      const p1 = P(f), p2 = P(f2);
      d.position.set(...p1); d.scale.setScalar(1); d.rotation.set(0, 0, 0); d.lookAt(...p2); d.updateMatrix();
      this.arrowMesh.setMatrixAt(ai++, d.matrix);
    }
    d.scale.setScalar(0); d.position.set(0, -50, 0); d.updateMatrix();
    for (let i = ai; i < Math.min(600, this.lastArrows || 0); i++) this.arrowMesh.setMatrixAt(i, d.matrix);
    this.lastArrows = ai;
    this.arrowMesh.instanceMatrix.needsUpdate = true;
    // брызги и маркеры
    this.markers = this.markers.filter((mk) => {
      mk.t -= dt;
      if (mk.splash) { const v = mk.m.userData.v; v[1] -= 18 * dt; mk.m.position.x += v[0] * dt; mk.m.position.y += v[1] * dt; mk.m.position.z += v[2] * dt; }
      mk.m.material.opacity = Math.max(0, mk.t);
      if (mk.t <= 0) { this.scene.remove(mk.m); return false; }
      return true;
    });
    const hull = [0, 1].map((side) => this.ships.filter((s) => s.side === side && this.active(s)).reduce((t, s) => t + s.hull, 0));
    const ba = $("bBalA");
    if (ba) ba.style.width = (100 * hull[0]) / Math.max(1, hull[0] + hull[1]) + "%";
    renderer.render(this.scene, this.camera);
  }
  updateCard(s) {
    const c = this.cards.get(s);
    if (!c) return;
    c.classList.toggle("sel", !!s.sel); c.classList.toggle("rout", s.routing || s.captured); c.classList.toggle("dead", s.gone || s.sinking);
    const bars = c.querySelectorAll(".bar i");
    bars[0].style.width = Math.max(0, (100 * s.hull) / s.hull0) + "%";
    bars[1].style.width = Math.max(0, (100 * s.crew) / s.crew0) + "%";
  }

  finish(winnerSide, retreat) {
    if (this.phase === "end") return;
    this.phase = "end";
    const playerWon = winnerSide === 0;
    const res = { 0: [], 1: [] };
    const rows = [];
    [this.pSide, this.eSide].forEach((side, si) => {
      let lost = 0;
      side.ships.forEach((src, idx) => {
        const s = this.ships.find((x) => x.side === si && x.idx === idx);
        let hp = src.hp;
        if (s) {
          if (s.sinking || s.captured || s.hull <= 0) hp = 0;
          else if (retreat && si === 0 && s.grap) hp = 0;
          else hp = Math.max(1, Math.round(s.hull));
        }
        if (!hp) lost++;
        res[si].push(hp);
      });
      rows.push(`<tr><td style="color:${this.colors[si]}">■ ${side.name}</td><td>${side.ships.length}</td><td>${lost}</td></tr>`);
    });
    $("bMsg").style.display = "block";
    $("bMsg").innerHTML = `<h2 style="margin:4px 0;color:${playerWon ? "#9be29b" : "#ff9b8a"}">${retreat ? "Флот отступил" : playerWon ? "Победа на море!" : "Поражение на море"}</h2>
      <table class="t"><tr><th></th><th>Кораблей</th><th>Потоплено и захвачено</th></tr>${rows.join("")}</table>
      <button class="primary" id="bBack" style="margin-top:10px">Вернуться на карту</button>`;
    $("bBack").onclick = () => {
      this.close();
      const attIsPlayer = this.cfg.player === "a";
      const attWon = attIsPlayer ? playerWon : !playerWon;
      this.done({ won: attWon, a: attIsPlayer ? res[0] : res[1], d: attIsPlayer ? res[1] : res[0] });
    };
  }
  close() {
    this.closed = true;
    cancelAnimationFrame(this.raf);
    this.unbind();
    this.scene.traverse((o) => { if (o.material) o.material.dispose(); if (o.geometry) o.geometry.dispose(); });
    if (this.canvas.parentNode) this.canvas.parentNode.removeChild(this.canvas);
    $("bLabels").innerHTML = ""; $("bCards").innerHTML = ""; $("bMsg").style.display = "none";
    $("bHelp").innerHTML = "ЛКМ — выбрать отряд (рамкой — несколько)<br>Щелчок по врагу — атаковать · ПКМ по земле — идти<br>WASD / стрелки — камера · колесо — приблизить<br>Q / E — повернуть · Ctrl+A — все войска<br>Пробел — пауза";
    document.querySelectorAll(".screen").forEach((s) => s.classList.toggle("on", this.prevScreen.includes(s.id)));
  }
}
