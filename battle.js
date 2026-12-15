// «Царства древности» — 3D-сражение (Three.js)
import * as THREE from "three";
import { mergeGeometries } from "three/addons/utils/BufferGeometryUtils.js";

const $ = (id) => document.getElementById(id);
let renderer = null;

export function runBattle(cfg) {
  return new Promise((resolve) => new Battle(cfg, resolve));
}

const BASE_SPEED = 6;
const EDGE = 330;
const box = (w, h, d, x, y, z) => new THREE.BoxGeometry(w, h, d).translate(x, y, z);
const sph = (r, x, y, z, half) => (half ? new THREE.SphereGeometry(r, 8, 4, 0, Math.PI * 2, 0, Math.PI / 2) : new THREE.SphereGeometry(r, 8, 6)).translate(x, y, z);

const G = {};
function initGeoms() {
  if (G.body) return;
  G.body = mergeGeometries([box(0.7, 1.1, 0.42, 0, 1.05, 0), box(0.26, 0.55, 0.3, -0.17, 0.27, 0), box(0.26, 0.55, 0.3, 0.17, 0.27, 0)]);
  G.head = sph(0.21, 0, 1.82, 0);
  G.helm = sph(0.24, 0, 1.86, 0, true);
  G.shield = box(0.62, 0.9, 0.08, -0.08, 1.05, 0.33);
  G.spear = box(0.05, 0.05, 3.0, 0.32, 1.35, 0.6);
  const legs = [];
  for (const sx of [-0.25, 0.25]) for (const sz of [-0.7, 0.7]) legs.push(box(0.18, 0.9, 0.18, sx, 0.45, sz));
  G.horse = mergeGeometries([box(0.7, 0.75, 1.9, 0, 1.25, 0), box(0.38, 0.75, 0.6, 0, 1.75, 1.05), box(0.3, 0.3, 0.6, 0, 2.05, 1.4), ...legs]);
  G.rider = box(0.55, 0.85, 0.38, 0, 2.2, -0.1);
  G.rhead = sph(0.2, 0, 2.85, -0.1);
  const el = [];
  for (const sx of [-0.65, 0.65]) for (const sz of [-1.1, 1.1]) el.push(box(0.6, 1.8, 0.6, sx, 0.9, sz));
  G.ele = mergeGeometries([box(2.0, 1.9, 3.3, 0, 2.7, 0), box(1.3, 1.3, 1.1, 0, 3.1, 2.1), box(0.28, 1.5, 0.28, 0, 1.9, 2.75), box(0.1, 1.0, 0.9, -0.75, 3.2, 1.9), box(0.1, 1.0, 0.9, 0.75, 3.2, 1.9), ...el]);
  G.howdah = box(1.4, 0.8, 1.5, 0, 4.0, -0.3);
  G.corpse = box(0.6, 0.22, 1.5, 0, 0.12, 0);
  G.arrow = box(0.05, 0.05, 1.1, 0, 0, 0);
  G.tree = mergeGeometries([new THREE.ConeGeometry(2.6, 7, 7).translate(0, 7, 0), new THREE.CylinderGeometry(0.4, 0.5, 3.6, 6).translate(0, 1.8, 0)]);
}

function colorDist(a, b) {
  const ca = new THREE.Color(a), cb = new THREE.Color(b);
  return Math.abs(ca.r - cb.r) + Math.abs(ca.g - cb.g) + Math.abs(ca.b - cb.b);
}

class Battle {
  constructor(cfg, done) {
    initGeoms();
    window.__battle = this;
    this.cfg = cfg; this.done = done;
    this.prevScreen = [...document.querySelectorAll(".screen.on")].map((s) => s.id);
    document.querySelectorAll(".screen").forEach((s) => s.classList.toggle("on", s.id === "battle"));
    this.pSide = cfg.player === "a" ? cfg.a : cfg.d;
    this.eSide = cfg.player === "a" ? cfg.d : cfg.a;
    this.siege = cfg.siege || null;
    this.engines = [];
    this.deployMin = 30;
    if (this.siege) {
      this.defSide = cfg.player === "d" ? 0 : 1; this.attSide = 1 - this.defSide;
      this.defSign = this.defSide === 0 ? 1 : -1;
      this.Zw = this.defSign * 62;
      this.gateHp = this.gateHp0 = 250 * this.siege.walls;
      this.gateOpen = false;
      this.ladderT = [0, 3, 5, 7][this.siege.walls];
      this.siegeLimit = 480; this.ft = 0;
      if (this.defSide === 0) this.deployMin = this.Zw + 6;
    }
    this.colors = [this.pSide.color, this.eSide.color];
    if (colorDist(this.colors[0], this.colors[1]) < 0.6) this.colors[1] = colorDist(this.colors[0], "#e8e8e8") > 0.8 ? "#e8e8e8" : "#c0392b";
    this.seed = Math.random() * 100;
    this.t = 0; this.speed = 1; this.paused = false; this.phase = "deploy";
    this.keys = {}; this.arrows = []; this.markers = [];
    this.setupRenderer();
    this.setupScene();
    if (this.siege) this.buildCity();
    this.setupUnits();
    if (this.siege) this.buildEngines();
    this.setupUI();
    this.bindInput();
    this.last = performance.now();
    this.loop = this.loop.bind(this);
    this.raf = requestAnimationFrame(this.loop);
  }

  // ---------- рельеф ----------
  H(x, z) {
    const s = this.seed;
    return 6 * Math.sin(x * 0.011 + s) * Math.cos(z * 0.009 + s * 0.7) + 2.5 * Math.sin(x * 0.027 + z * 0.019 + s * 1.3) + 1.2 * Math.cos(z * 0.041 - x * 0.013);
  }

  setupRenderer() {
    if (!renderer) {
      renderer = new THREE.WebGLRenderer({ antialias: true });
      renderer.setPixelRatio(Math.min(window.devicePixelRatio, 2));
    }
    renderer.setSize(window.innerWidth, window.innerHeight);
    $("battle").prepend(renderer.domElement);
    this.canvas = renderer.domElement;
  }

  setupScene() {
    const sc = (this.scene = new THREE.Scene());
    const sky = 0xa9c9e4;
    sc.background = new THREE.Color(sky);
    sc.fog = new THREE.Fog(sky, 380, 1100);
    sc.add(new THREE.HemisphereLight(0xe6f2ff, 0x5a4a30, 1.0));
    const sun = new THREE.DirectionalLight(0xfff0d0, 1.4);
    sun.position.set(200, 320, 120);
    sc.add(sun);
    this.camera = new THREE.PerspectiveCamera(55, window.innerWidth / window.innerHeight, 1, 3000);
    this.cam = { x: 0, z: 45, dist: 210, yaw: 0, pitch: 0.6 };

    const g = new THREE.PlaneGeometry(1600, 1600, 160, 160).rotateX(-Math.PI / 2);
    const pos = g.attributes.position;
    const col = new Float32Array(pos.count * 3);
    const c = new THREE.Color();
    for (let i = 0; i < pos.count; i++) {
      const x = pos.getX(i), z = pos.getZ(i);
      const h = this.H(x, z);
      pos.setY(i, h);
      const n = Math.sin(x * 0.07 + z * 0.05) * 0.5 + Math.sin(x * 0.21 - z * 0.17) * 0.5;
      c.setHSL(0.24 + n * 0.02, 0.38 + n * 0.08, 0.3 + h * 0.012 + n * 0.03);
      col[i * 3] = c.r; col[i * 3 + 1] = c.g; col[i * 3 + 2] = c.b;
    }
    g.setAttribute("color", new THREE.BufferAttribute(col, 3));
    g.computeVertexNormals();
    this.ground = new THREE.Mesh(g, new THREE.MeshLambertMaterial({ vertexColors: true }));
    sc.add(this.ground);

    // лес по краям поля
    const trees = [];
    for (let i = 0; i < 700; i++) {
      const x = (Math.random() - 0.5) * 1400, z = (Math.random() - 0.5) * 1400;
      if (Math.abs(x) < 260 && Math.abs(z) < 300) continue;
      trees.push([x, z]);
    }
    const tm = new THREE.InstancedMesh(G.tree, new THREE.MeshLambertMaterial({ color: 0x2f5a2a }), trees.length);
    const d = new THREE.Object3D();
    trees.forEach(([x, z], i) => { d.position.set(x, this.H(x, z), z); d.scale.setScalar(0.7 + Math.random() * 0.8); d.updateMatrix(); tm.setMatrixAt(i, d.matrix); });
    sc.add(tm);
  }

  // ---------- отряды ----------
  setupUnits() {
    this.units = [];
    const sides = [this.pSide, this.eSide];
    sides.forEach((side, si) => side.units.forEach((src, idx) => { if (src.men > 0) this.units.push(this.makeUnit(si, src, idx)); }));
    sides.forEach((_, si) => this.deploy(si));
    // меши
    const cnt = { inf: 0, cav: 0, ele: 0 };
    for (const u of this.units) { u.base = cnt[u.kind]; cnt[u.kind] += u.nf; }
    const mat = () => new THREE.MeshLambertMaterial({ color: 0xffffff });
    const mk = (geom, n, color) => {
      const m = new THREE.InstancedMesh(geom, color !== undefined ? new THREE.MeshLambertMaterial({ color }) : mat(), Math.max(1, n));
      m.instanceMatrix.setUsage(THREE.DynamicDrawUsage);
      m.frustumCulled = false;
      this.scene.add(m);
      return m;
    };
    this.M = {
      body: mk(G.body, cnt.inf), head: mk(G.head, cnt.inf, 0xd9a77c), helm: mk(G.helm, cnt.inf, 0x8a6d3b), shield: mk(G.shield, cnt.inf), spear: mk(G.spear, cnt.inf, 0x6b4f2a),
      horse: mk(G.horse, cnt.cav), rider: mk(G.rider, cnt.cav), rhead: mk(G.rhead, cnt.cav, 0xd9a77c),
      ele: mk(G.ele, cnt.ele, 0x8c8c88), howdah: mk(G.howdah, cnt.ele),
      corpse: mk(G.corpse, 3000), arrow: mk(G.arrow, 800, 0x2b1d0e),
    };
    const col = new THREE.Color();
    for (const u of this.units) {
      const sideCol = new THREE.Color(this.colors[u.side]);
      const dark = sideCol.clone().multiplyScalar(0.65);
      for (let k = 0; k < u.nf; k++) {
        const i = u.base + k;
        if (u.kind === "inf") { this.M.body.setColorAt(i, sideCol); this.M.shield.setColorAt(i, dark); }
        else if (u.kind === "cav") { col.setHSL(0.07, 0.45, 0.18 + Math.random() * 0.2); this.M.horse.setColorAt(i, col); this.M.rider.setColorAt(i, sideCol); }
        else this.M.howdah.setColorAt(i, sideCol);
      }
    }
    for (const m of Object.values(this.M)) if (m.instanceColor) m.instanceColor.needsUpdate = true;
    this.corpseN = 0;
    const dd = new THREE.Object3D(); dd.scale.setScalar(0); dd.updateMatrix();
    for (let i = 0; i < 3000; i++) this.M.corpse.setMatrixAt(i, dd.matrix);
    for (let i = 0; i < 800; i++) this.M.arrow.setMatrixAt(i, dd.matrix);
    this.sideMen0 = [0, 1].map((s) => this.units.filter((u) => u.side === s).reduce((t, u) => t + u.men0, 0));
    this.genU = [0, 1].map((s) => this.units.find((u) => u.side === s && u.isGen) || null);
    this.genDown = [false, false];
    this.selRects = new Map();
  }

  makeUnit(side, src, idx) {
    const kind = src.kind;
    const ratio = kind === "ele" ? 1 : 2;
    const nf = Math.max(kind === "ele" ? 1 : 4, Math.ceil(src.men / ratio));
    let files, sx, sz;
    if (kind === "inf") {
      files = Math.ceil(Math.sqrt(nf * (src.rng ? 3 : src.pike ? 3 : 4.5)));
      sx = src.rng ? 2.0 : 1.4; sz = src.rng ? 2.0 : src.pike ? 1.3 : 1.6;
    } else if (kind === "cav") { files = Math.ceil(Math.sqrt(nf * 2.5)); sx = 2.4; sz = 3.4; }
    else { files = nf <= 6 ? nf : Math.ceil(nf / 2); sx = 6; sz = 7; }
    files = Math.min(files, nf);
    const ranks = Math.ceil(nf / files);
    const hpPer = src.hp || 1;
    const u = {
      side, idx, src, name: src.name, icon: src.icon, kind, cls: src.cls,
      atk: src.atk, def: src.def, cha: src.cha || 0, rng: src.rng || 0, range: src.range || 0, anti: !!src.anti, pike: !!src.pike, kite: !!src.kite,
      spd: src.spd, men0: src.men, hpPer, hp: src.men * hpPer, ratio, nf, files, ranks, sx, sz,
      w: files * sx, d: ranks * sz, x: 0, z: 0, dir: side === 0 ? Math.PI : 0,
      order: null, routing: false, rallied: false, gone: false, morale: src.mor * 10 + 20, mor0: src.mor * 10 + 20,
      foes: [], prevFoes: new Set(), chargeT: 0, ammo: src.rng ? 55 : 0, fireT: 0, moving: 0, aiT: 0, lossAcc: 0,
      fx: new Float32Array(nf), fz: new Float32Array(nf), shown: nf, safeT: 0, target: null,
    };
    if (this.siege && side === this.defSide) { u.morale += 10; u.mor0 += 10; }
    u.isGen = !!src.gen;
    const g = [this.pSide, this.eSide][side].gen;
    if (g) {
      const tr = g.traits || [];
      const mb = g.stars * 3 + (tr.includes("stead") ? 15 : 0) + (tr.includes("loved") ? 5 : 0) - (tr.includes("reckless") ? 10 : 0);
      u.morale += mb; u.mor0 += mb;
      u.atk *= 1 + 0.03 * (g.stars - 1) + (tr.includes("tactic") ? 0.1 : 0) + (tr.includes("reckless") ? 0.08 : 0) - (tr.includes("hesitant") ? 0.1 : 0);
    }
    u.rad = (Math.max(u.w, u.d) / 2) * 0.8;
    u.r2 = Math.min(u.w, u.d) / 2 + 1;
    return u;
  }

  deploy(si) {
    const us = this.units.filter((u) => u.side === si);
    const sign = si === 0 ? 1 : -1;
    const z0 = (this.siege && si === this.defSide ? 92 : 115) * sign;
    const front = us.filter((u) => u.rng && u.kind === "inf" || u.kind === "ele");
    const melee = us.filter((u) => u.kind === "inf" && !u.rng);
    const cav = us.filter((u) => u.kind === "cav");
    const row = (list, z) => {
      const rows = [[]]; let wsum = 0;
      for (const u of list) { if (wsum + u.w > 230 && rows[rows.length - 1].length) { rows.push([]); wsum = 0; } rows[rows.length - 1].push(u); wsum += u.w + 4; }
      rows.forEach((r, ri) => {
        const total = r.reduce((t, u) => t + u.w + 4, -4);
        let x = -total / 2;
        for (const u of r) { u.x = x + u.w / 2; u.z = z + ri * 22 * sign; x += u.w + 4; }
      });
      return rows[0].reduce((t, u) => t + u.w + 4, -4);
    };
    const mw = row(melee, z0);
    row(front, z0 - 24 * sign);
    let l = -Math.max(mw, 60) / 2 - 8, r = Math.max(mw, 60) / 2 + 8;
    cav.forEach((u, i) => {
      if (i % 2 === 0) { u.x = r + u.w / 2; r += u.w + 4; } else { u.x = l - u.w / 2; l -= u.w + 4; }
      u.z = z0 + 6 * sign;
    });
    for (const u of us) { u.dir = si === 0 ? Math.PI : 0; this.layout(u, true); }
  }

  alive(u) { return Math.ceil(u.hp / u.hpPer - 1e-6); }
  active(u) { return !u.gone && !u.routing && u.hp > 0; }
  fwd(u) { return [Math.sin(u.dir), Math.cos(u.dir)]; }
  local(u, x, z) {
    const dx = x - u.x, dz = z - u.z, s = Math.sin(u.dir), c = Math.cos(u.dir);
    return [dx * c - dz * s, dx * s + dz * c];
  }
  wside(z) { return z < this.Zw ? -1 : 1; }
  contact(a, b) {
    if (this.siege && this.wside(a.z) !== this.wside(b.z) && !(a.climbing && Math.abs(b.z - this.Zw) < 14) && !(b.climbing && Math.abs(a.z - this.Zw) < 14)) return false;
    const chk = (p, q) => { const [lx, lz] = this.local(p, q.x, q.z); return Math.abs(lx) < p.w / 2 + q.r2 * 0.8 && Math.abs(lz) < p.d / 2 + q.r2 + 0.5; };
    return chk(a, b) || chk(b, a);
  }

  // ---------- интерфейс ----------
  setupUI() {
    const c = this.cfg;
    $("bTop").innerHTML = `<span class="ttl">${c.title}</span>
      <span style="color:${this.colors[0]}">■</span> ${this.pSide.name}
      <div id="bBal"><div id="bBalA" style="background:${this.colors[0]};width:50%"></div><div id="bBalB" style="background:${this.colors[1]};flex:1"></div></div>
      ${this.eSide.name} <span style="color:${this.colors[1]}">■</span>
      <span style="flex:1"></span>${this.siege ? '<span id="bTimer" style="color:#ffe08a"></span>' : ""}
      <button data-sp="0">⏸</button><button data-sp="1">1×</button><button data-sp="2">2×</button><button data-sp="4">4×</button>
      <button id="bRetreat" class="danger">Отступить</button>`;
    $("bTop").querySelectorAll("[data-sp]").forEach((b) => (b.onclick = () => { const v = +b.dataset.sp; if (v === 0) this.paused = !this.paused; else { this.speed = v; this.paused = false; } }));
    $("bRetreat").onclick = () => { if (this.phase !== "end") this.finish(1, true); };
    $("bMsg").style.display = "block";
    $("bMsg").innerHTML = `<b>Расстановка.</b> Передвиньте отряды (выделите и щёлкните правой кнопкой по своей половине поля).<br><button class="primary" id="bGo" style="margin-top:6px">⚔ В бой!</button>`;
    $("bGo").onclick = () => { this.phase = "fight"; $("bMsg").style.display = "none"; };
    this.labels = new Map();
    $("bLabels").innerHTML = "";
    for (const u of this.units) {
      const el = document.createElement("div");
      el.className = "ul";
      el.style.background = this.colors[u.side];
      $("bLabels").appendChild(el);
      this.labels.set(u, el);
    }
    $("bCards").innerHTML = "";
    this.cards = new Map();
    for (const u of this.units.filter((u) => u.side === 0)) {
      const el = document.createElement("div");
      el.className = "uc";
      el.innerHTML = `<div class="ic">${u.icon}</div><div class="nm">${u.name}</div><div class="bars"><span class="bar"><i></i></span><span class="bar mor"><i></i></span></div>`;
      el.onclick = (e) => { if (!e.shiftKey) this.units.forEach((x) => (x.sel = false)); u.sel = !u.sel || !e.shiftKey; };
      el.ondblclick = () => { this.cam.x = u.x; this.cam.z = u.z + 40; };
      $("bCards").appendChild(el);
      this.cards.set(u, el);
    }
  }

  bindInput() {
    const cv = this.canvas;
    this.h = {
      kd: (e) => {
        this.keys[e.code] = true;
        if (e.code === "Space") { this.paused = !this.paused; e.preventDefault(); }
        if (e.code === "KeyA" && (e.ctrlKey || e.metaKey)) { e.preventDefault(); this.units.forEach((u) => (u.sel = u.side === 0 && this.active(u))); }
        if (e.code === "Escape") this.units.forEach((u) => (u.sel = false));
      },
      ku: (e) => { this.keys[e.code] = false; },
      md: (e) => { this.mouse = { b: e.button, x: e.clientX, y: e.clientY, moved: false, yaw: this.cam.yaw, pitch: this.cam.pitch }; },
      mm: (e) => {
        const m = this.mouse;
        if (!m) { this.aim = e.target === cv ? this.aimAt(e) : null; cv.style.cursor = this.aim ? "crosshair" : ""; return; }
        const dx = e.clientX - m.x, dy = e.clientY - m.y;
        if (Math.abs(dx) + Math.abs(dy) > 6) m.moved = true;
        if (!m.moved) return;
        if (m.b === 2 || m.b === 1) { this.cam.yaw = m.yaw - dx * 0.006; this.cam.pitch = Math.min(1.45, Math.max(0.25, m.pitch + dy * 0.004)); }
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
            if (!e.shiftKey) this.units.forEach((u) => (u.sel = false));
            for (const u of this.units) {
              if (u.side !== 0 || !this.active(u)) continue;
              const p = this.screen(u.x, this.H(u.x, u.z) + 1, u.z);
              if (p && p.x >= x1 && p.x <= x2 && p.y >= y1 && p.y <= y2) u.sel = true;
            }
          } else this.leftClick(e);
        } else if (m.b === 2 && !m.moved) this.rightClick(e);
      },
      wh: (e) => { e.preventDefault(); this.cam.dist = Math.min(520, Math.max(25, this.cam.dist * (e.deltaY > 0 ? 1.12 : 0.89))); },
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

  groundPoint(e) {
    const r = this.canvas.getBoundingClientRect();
    const v = new THREE.Vector2(((e.clientX - r.left) / r.width) * 2 - 1, -((e.clientY - r.top) / r.height) * 2 + 1);
    const rc = new THREE.Raycaster();
    rc.setFromCamera(v, this.camera);
    const hit = rc.intersectObject(this.ground)[0];
    return hit ? hit.point : null;
  }
  unitAt(p, side) {
    let best = null, bd = 1e9;
    for (const u of this.units) {
      if (u.gone || (side !== undefined && u.side !== side)) continue;
      const [lx, lz] = this.local(u, p.x, p.z);
      if (Math.abs(lx) < u.w / 2 + 3 && Math.abs(lz) < u.d / 2 + 3) {
        const d = Math.hypot(lx, lz);
        if (d < bd) { bd = d; best = u; }
      }
    }
    return best;
  }
  // Враг под мышкой: по подписи, по самому отряду или рядом с ним
  aimAt(e) {
    if (this.phase !== "fight" || !this.units.some((u) => u.sel && this.active(u))) return null;
    let best = null, bd = 1e9;
    for (const u of this.units) {
      if (u.side !== 1 || u.gone || u.hp <= 0) continue; // бегущих тоже можно преследовать
      const el = this.labels.get(u), p = this.screen(u.x, this.H(u.x, u.z) + 1, u.z);
      if (el && el.style.display !== "none") {
        const lx = Math.abs(e.clientX - parseFloat(el.style.left)), ly = parseFloat(el.style.top) - e.clientY;
        if (lx < 42 && ly > -6 && ly < 28 && lx * 0.3 < bd) { bd = lx * 0.3; best = u; }
      }
      if (p) { const d = Math.hypot(p.x - e.clientX, p.y - e.clientY); if (d < 34 && d < bd) { bd = d; best = u; } }
    }
    if (best) return best;
    const g = this.groundPoint(e), u = g && this.unitAt(g, 1);
    return u && u.hp > 0 ? u : null;
  }
  orderAttack(enemy) {
    for (const u of this.units) if (u.sel && this.active(u)) u.order = { type: "attack", target: enemy };
    this.marker(enemy.x, enemy.z, 0xff4444);
  }
  leftClick(e) {
    const p = this.groundPoint(e);
    if (!p) return;
    const u = this.unitAt(p, 0), foe = u && this.active(u) ? null : this.aimAt(e);
    if (foe) { this.orderAttack(foe); return; }
    if (!e.shiftKey) this.units.forEach((x) => (x.sel = false));
    if (u && this.active(u)) u.sel = e.shiftKey ? !u.sel : true;
  }
  rightClick(e) {
    const foe = this.aimAt(e);
    if (foe) { this.orderAttack(foe); return; }
    const p = this.groundPoint(e);
    if (!p) return;
    const sel = this.units.filter((u) => u.sel && this.active(u));
    if (!sel.length) return;
    let px = p.x, pz = p.z;
    if (this.phase === "deploy") pz = Math.max(pz, this.deployMin);
    const cx = sel.reduce((t, u) => t + u.x, 0) / sel.length, cz = sel.reduce((t, u) => t + u.z, 0) / sel.length;
    const far = Math.hypot(px - cx, pz - cz) > 12;
    const dir = far ? Math.atan2(px - cx, pz - cz) : null;
    for (const u of sel) {
      let tx = px + (sel.length > 1 ? u.x - cx : 0), tz = pz + (sel.length > 1 ? u.z - cz : 0);
      if (this.phase === "deploy") tz = Math.max(tz, this.deployMin);
      u.order = { type: "move", x: tx, z: tz, dir: dir ?? u.dir, disengage: u.foes.length > 0 };
    }
    this.marker(px, pz, 0x66ff66);
  }
  marker(x, z, color) {
    const m = new THREE.Mesh(new THREE.ConeGeometry(1.4, 4, 8).rotateX(Math.PI), new THREE.MeshBasicMaterial({ color, transparent: true }));
    m.position.set(x, this.H(x, z) + 3, z);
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
    const realDt = Math.min(0.05, (now - this.last) / 1000);
    this.last = now;
    this.updateCamera(realDt);
    if (!this.paused && this.phase !== "end") {
      const steps = this.speed;
      for (let i = 0; i < steps; i++) this.step(realDt);
    }
    this.render(realDt);
    this.raf = requestAnimationFrame(this.loop);
  }
  updateCamera(dt) {
    const c = this.cam, k = this.keys, sp = c.dist * 1.2 * dt;
    const fx = -Math.sin(c.yaw), fz = -Math.cos(c.yaw);
    if (k.KeyW || k.ArrowUp) { c.x += fx * sp; c.z += fz * sp; }
    if (k.KeyS || k.ArrowDown) { c.x -= fx * sp; c.z -= fz * sp; }
    if (k.KeyA && !k.ControlLeft || k.ArrowLeft) { c.x += fz * sp; c.z -= fx * sp; }
    if (k.KeyD || k.ArrowRight) { c.x -= fz * sp; c.z += fx * sp; }
    if (k.KeyQ) c.yaw += 1.4 * dt;
    if (k.KeyE) c.yaw -= 1.4 * dt;
    c.x = Math.max(-500, Math.min(500, c.x)); c.z = Math.max(-500, Math.min(500, c.z));
    const ty = this.H(c.x, c.z);
    this.camera.position.set(c.x + Math.sin(c.yaw) * Math.cos(c.pitch) * c.dist, ty + Math.sin(c.pitch) * c.dist, c.z + Math.cos(c.yaw) * Math.cos(c.pitch) * c.dist);
    const minY = this.H(this.camera.position.x, this.camera.position.z) + 4;
    if (this.camera.position.y < minY) this.camera.position.y = minY;
    this.camera.lookAt(c.x, ty, c.z);
  }

  step(dt) {
    this.t += dt;
    if (this.siege && this.phase === "fight") {
      this.ft += dt;
      this.siegeStep(dt);
      if (this.ft > this.siegeLimit) { this.finish(this.defSide); return; }
    }
    const U = this.units;
    const fight = this.phase === "fight";
    if (fight) {
      // контакты
      for (const u of U) { u.prevFoes = new Set(u.foes); u.foes = []; }
      for (const a of U) {
        if (a.side !== 0 || a.gone || a.hp <= 0) continue;
        for (const b of U) {
          if (b.side !== 1 || b.gone || b.hp <= 0) continue;
          if (a.routing && b.routing) continue;
          if (this.contact(a, b)) { a.foes.push(b); b.foes.push(a); }
        }
      }
      this.aiTick(dt);
    }
    // движение
    for (const u of U) {
      if (u.gone || u.hp <= 0) continue;
      this.moveUnit(u, dt, fight);
    }
    // раздвигаем свои отряды
    for (let i = 0; i < U.length; i++) for (let j = i + 1; j < U.length; j++) {
      const a = U[i], b = U[j];
      if (a.side !== b.side || a.gone || b.gone || a.foes.length || b.foes.length) continue;
      const dx = b.x - a.x, dz = b.z - a.z, d = Math.hypot(dx, dz) || 0.01, min = (a.rad + b.rad) * 0.75;
      if (d < min) { const p = ((min - d) / d) * 0.5 * Math.min(1, dt * 3); a.x -= dx * p; a.z -= dz * p; b.x += dx * p; b.z += dz * p; }
    }
    if (!fight) return;
    // бой
    for (const u of U) { u.dmgIn = 0; u.flank = 0; }
    for (const u of U) {
      if (u.gone || u.hp <= 0) continue;
      if (u.chargeT > 0) u.chargeT -= dt;
      if (u.foes.length) {
        for (const f of u.foes) if (!u.prevFoes.has(f) && u.moving > 0.5 && !u.routing) u.chargeT = 3;
        if (u.routing) continue;
        const men = this.alive(u);
        const front = Math.min(men, u.files * u.ratio * 1.3);
        for (const f of u.foes) {
          let mod = 1;
          if (u.chargeT > 0) mod *= 1 + u.cha / 6;
          const [ffx, ffz] = this.fwd(f);
          const vx = u.x - f.x, vz = u.z - f.z, vl = Math.hypot(vx, vz) || 1;
          const dot = (ffx * vx + ffz * vz) / vl;
          if (dot < -0.5) { mod *= 1.8; f.flank = Math.max(f.flank, 2); } else if (dot < 0.35) { mod *= 1.35; f.flank = Math.max(f.flank, 1); }
          if (u.anti && f.kind !== "inf") mod *= 2;
          if (u.kind !== "inf" && f.anti && dot >= 0.35) mod *= 0.6;
          if (u.kind === "ele" && !f.anti) mod *= 1.4;
          if (u.kind === "cav" && f.rng && f.kind === "inf") mod *= 1.5;
          if (f.routing) mod *= 2;
          if (this.siege) { if (u.climbing) mod *= 0.8; if (f.climbing) mod *= 1.15; }
          const k = (0.065 * front * u.atk / (u.atk + f.def)) * mod / u.foes.length;
          f.hp -= k * dt; f.dmgIn += k * dt;
          if (u.kind === "ele") f.morale -= 2 * dt;
        }
      } else if (u.rng && u.ammo > 0 && !u.routing) {
        let tgt = u.order && u.order.type === "attack" && !u.order.target.gone ? u.order.target : null;
        if (tgt && Math.hypot(tgt.x - u.x, tgt.z - u.z) > u.range) tgt = null;
        if (!tgt) tgt = this.nearestEnemy(u, u.range);
        if (tgt) {
          if (u.moving < 0.3) u.dir = this.turn(u.dir, Math.atan2(tgt.x - u.x, tgt.z - u.z), 3 * dt);
          const men = this.alive(u);
          let mod = 1;
          const [ffx, ffz] = this.fwd(tgt);
          const vx = u.x - tgt.x, vz = u.z - tgt.z, vl = Math.hypot(vx, vz) || 1;
          if ((ffx * vx + ffz * vz) / vl < 0.3) mod *= 1.5;
          if (this.siege && tgt.side === this.defSide && this.wside(tgt.z) === this.defSign && this.wside(u.z) !== this.defSign && Math.abs(tgt.z - this.Zw) < 30) mod *= 0.5;
          const k = (0.008 * Math.min(men, 100) * u.rng / (1 + tgt.def * 0.25)) * mod;
          tgt.hp -= k * dt; tgt.dmgIn += k * dt;
          u.ammo -= dt;
          u.fireT -= dt;
          if (u.fireT <= 0) { u.fireT = 0.3; this.volley(u, tgt); }
        }
      }
    }
    // мораль
    const menNow = [0, 1].map((s) => U.filter((u) => u.side === s && !u.gone).reduce((t, u) => t + Math.max(0, u.hp / u.hpPer), 0));
    for (let s = 0; s < 2; s++) {
      const gu = this.genU[s];
      if (gu && !this.genDown[s] && (gu.gone || gu.routing || gu.hp <= 0)) {
        this.genDown[s] = true;
        for (const o of U) if (o.side === s && !o.gone && o !== gu) o.morale -= 20;
        this.flash(s === 0 ? "Ваш полководец пал или бежит!" : "Вражеский полководец пал или бежит!");
      }
    }
    for (const u of U) {
      if (u.gone) continue;
      if (u.hp <= 0) { u.gone = true; u.hp = 0; continue; }
      const gu = this.genU[u.side];
      const aura = gu && gu !== u && !this.genDown[u.side] && Math.hypot(gu.x - u.x, gu.z - u.z) < 80;
      u.morale -= (u.dmgIn / u.men0) * 110 * (aura ? 0.75 : 1);
      if (u.flank === 2) u.morale -= 6 * dt; else if (u.flank === 1) u.morale -= 2 * dt;
      if (menNow[u.side] < this.sideMen0[u.side] * 0.4) u.morale -= 1.5 * dt;
      if (!u.foes.length && u.dmgIn === 0) u.morale = Math.min(u.mor0, u.morale + 2 * dt);
      if (!u.routing && u.morale <= 0) {
        u.routing = true; u.order = null; u.sel = false; u.safeT = 0;
        for (const o of U) if (o.side === u.side && o !== u && !o.gone && Math.hypot(o.x - u.x, o.z - u.z) < 50) o.morale -= 8;
      }
      if (u.routing) {
        const near = this.nearestEnemy(u, 60, true);
        u.safeT = near ? 0 : u.safeT + dt;
        if (!u.rallied && u.safeT > 6 && this.alive(u) > u.men0 * 0.25) { u.routing = false; u.rallied = true; u.morale = 25; }
        if (Math.abs(u.x) > EDGE || Math.abs(u.z) > EDGE) u.gone = true;
      }
    }
    // конец
    const act = [0, 1].map((s) => U.some((u) => u.side === s && this.active(u)));
    if (!act[0] || !act[1]) {
      this.endT = (this.endT || 0) + dt;
      if (this.endT > 1.5) this.finish(act[0] ? 0 : 1);
    }
  }

  nearestEnemy(u, maxD, any) {
    let best = null, bd = maxD;
    for (const o of this.units) {
      if (o.side === u.side || o.gone || o.hp <= 0 || (!any && o.routing)) continue;
      const d = Math.hypot(o.x - u.x, o.z - u.z) - o.r2;
      if (d < bd) { bd = d; best = o; }
    }
    return best;
  }
  turn(a, b, max) {
    let d = b - a;
    while (d > Math.PI) d -= Math.PI * 2;
    while (d < -Math.PI) d += Math.PI * 2;
    return a + Math.max(-max, Math.min(max, d));
  }

  moveUnit(u, dt, fight) {
    const sp = BASE_SPEED * u.spd;
    const prevZ = u.z;
    let tx = null, tz = null, faceDir = null, speedMul = 1;
    if (u.routing) {
      const away = u.side === 0 ? 1 : -1;
      tx = u.x * 1.02; tz = u.z + away * 60; speedMul = 1.1;
    } else if (u.foes.length && u.order && u.order.type === "move" && !u.order.disengage) u.order = null;
    if (u.routing) {
    } else if (u.foes.length && !(u.order && u.order.type === "move")) {
      const f = u.foes[0];
      faceDir = Math.atan2(f.x - u.x, f.z - u.z);
    } else if (u.order) {
      const o = u.order;
      if (o.type === "move") {
        if (Math.hypot(o.x - u.x, o.z - u.z) < 1) { faceDir = o.dir; if (Math.abs(this.turn(u.dir, o.dir, 9) - u.dir) < 0.05) u.order = null; }
        else { tx = o.x; tz = o.z; if (u.foes.length) speedMul = 0.5; }
      } else if (o.type === "attack") {
        const t = o.target;
        if (t.gone || t.hp <= 0 || (t.routing && u.kind === "inf" && Math.hypot(t.x - u.x, t.z - u.z) > 70)) u.order = null;
        else {
          const d = Math.hypot(t.x - u.x, t.z - u.z);
          if (u.rng && u.ammo > 0 && !u.foes.length) { if (d > u.range * 0.9) { tx = t.x; tz = t.z; } else faceDir = Math.atan2(t.x - u.x, t.z - u.z); }
          else { tx = t.x; tz = t.z; }
        }
      }
    }
    if (u.kite && !u.routing && fight) {
      const threat = this.units.find((o) => o.side !== u.side && this.active(o) && !o.rng && Math.hypot(o.x - u.x, o.z - u.z) < 32);
      if (threat && u.ammo > 0) { tx = u.x + (u.x - threat.x); tz = u.z + (u.z - threat.z); }
    }
    u.climbing = false;
    if (this.siege && tx !== null && !u.routing && fight) {
      const ws = this.wside(u.z), ts = this.wside(tz);
      if (ws !== ts) {
        const canClimb = u.side === this.attSide && u.kind === "inf";
        if (this.gateOpen && (!canClimb || Math.abs(u.x) < 15)) {
          if (Math.abs(u.x) > 6 || Math.abs(u.z - this.Zw) > 9) { tx = 0; tz = this.Zw + ws * 8; }
          else { tx = 0; tz = this.Zw - ws * 10; }
        } else if (canClimb) {
          let cx = Math.max(-300, Math.min(300, u.x));
          for (const e of this.engines) if (e.type === "tower" && e.docked && Math.abs(e.x - u.x) < 25) cx = e.x;
          const face = this.Zw + ws * 3.5;
          if (Math.hypot(u.x - cx, u.z - face) > 2) { tx = cx; tz = face; }
          else {
            u.climbing = true; tx = null; faceDir = ws > 0 ? Math.PI : 0;
            const tower = this.engines.some((e) => e.type === "tower" && e.docked && Math.abs(e.x - u.x) < 8);
            u.climbT = (u.climbT || 0) + dt;
            if (u.climbT >= (tower ? 1.5 : this.ladderT)) { u.z = this.Zw - ws * 5; u.climbT = 0; u.climbing = false; u.crossed = true; }
          }
        } else { tx = u.x; tz = this.Zw + ws * 5; }
      }
    }
    if (!u.climbing) u.climbT = 0;
    u.moving = 0;
    if (tx !== null) {
      const dx = tx - u.x, dz = tz - u.z, d = Math.hypot(dx, dz);
      if (d > 0.3) {
        const want = Math.atan2(dx, dz);
        u.dir = this.turn(u.dir, want, (u.kind === "inf" ? 2.2 : 3) * dt);
        const v = Math.min(d, sp * speedMul * dt);
        u.x += (dx / d) * v; u.z += (dz / d) * v;
        u.moving = v / dt / sp;
      }
    } else if (faceDir !== null) u.dir = this.turn(u.dir, faceDir, 1.8 * dt);
    if (this.siege && !u.routing) {
      const before = this.wside(prevZ), after = this.wside(u.z);
      if (before !== after && !u.crossed && !(this.gateOpen && Math.abs(u.x) < 8)) u.z = this.Zw + before * 3.4;
      u.crossed = false;
    }
    if (!u.routing) { u.x = Math.max(-EDGE + 10, Math.min(EDGE - 10, u.x)); u.z = Math.max(-EDGE + 10, Math.min(EDGE - 10, u.z)); }
  }

  aiTick(dt) {
    if (this.siege) return this.siegeAI(dt);
    const enemyAttacks = this.cfg.player === "d";
    const mine = this.units.filter((u) => u.side === 1 && this.active(u));
    if (!this.aiAwake) {
      const cz = mine.reduce((t, u) => t + u.z, 0) / (mine.length || 1);
      const close = this.units.some((u) => u.side === 0 && this.active(u) && Math.abs(u.z - cz) < 140);
      const hurt = mine.some((u) => u.hp < u.men0 * u.hpPer * 0.97);
      if (enemyAttacks || close || hurt || this.t > 45) this.aiAwake = true;
      if (!this.aiAwake) return;
    }
    for (const u of mine) {
      u.aiT -= dt;
      if (u.aiT > 0) continue;
      u.aiT = 0.6 + Math.random() * 0.4;
      const tgtOk = u.order && u.order.type === "attack" && !u.order.target.gone && !u.order.target.routing;
      if (u.rng && u.ammo > 0) {
        const t = this.nearestEnemy(u, 1e9);
        if (t) u.order = { type: "attack", target: t };
        continue;
      }
      if (tgtOk && Math.random() < 0.7) continue;
      if (u.isGen) {
        const t = this.nearestEnemy(u, 45);
        if (t) u.order = { type: "attack", target: t };
        else { const own = mine.filter((o) => o !== u); if (own.length) { const cx = own.reduce((t, o) => t + o.x, 0) / own.length, cz = own.reduce((t, o) => t + o.z, 0) / own.length; u.order = { type: "move", x: cx, z: cz - 35, dir: u.dir }; } }
        continue;
      }
      let best = null, bs = -1e9;
      for (const o of this.units) {
        if (o.side !== 0 || !this.active(o)) continue;
        const d = Math.hypot(o.x - u.x, o.z - u.z);
        let s = -d;
        if (u.kind === "cav") { if (o.rng) s += 60; if (o.foes.length) s += 50; if (o.anti) s -= 60; }
        if (u.kind === "ele" && o.anti) s -= 30;
        if (s > bs) { bs = s; best = o; }
      }
      if (best) u.order = { type: "attack", target: best };
    }
  }

  volley(u, t) {
    for (let i = 0; i < 3; i++) {
      const a = Math.floor(Math.random() * Math.max(1, Math.min(u.shown, u.nf)));
      const b = Math.floor(Math.random() * Math.max(1, Math.min(t.shown, t.nf)));
      const sx = u.fx[a], sz = u.fz[a], ex = t.fx[b] + (Math.random() - 0.5) * 2, ez = t.fz[b] + (Math.random() - 0.5) * 2;
      const d = Math.hypot(ex - sx, ez - sz);
      if (this.arrows.length > 790) this.arrows.shift();
      this.arrows.push({ sx, sy: this.H(sx, sz) + 1.8, sz, ex, ey: this.H(ex, ez) + 0.5, ez, t: 0, T: 0.4 + d / 90, h: d * 0.22 });
    }
  }

  // ---------- построение и отрисовка ----------
  layout(u, snap) {
    const n = u.nf, s = Math.sin(u.dir), c = Math.cos(u.dir);
    for (let k = 0; k < n; k++) {
      const file = k % u.files, rank = Math.floor(k / u.files);
      const lx = (file - (u.files - 1) / 2) * u.sx, lz = ((u.ranks - 1) / 2 - rank) * u.sz;
      const x = u.x + lx * c + lz * s, z = u.z - lx * s + lz * c;
      if (snap) { u.fx[k] = x; u.fz[k] = z; }
    }
  }

  render(dt) {
    const d = this.dummy || (this.dummy = new THREE.Object3D());
    const M = this.M;
    const runDt = this.paused || this.phase === "end" ? 0 : dt * this.speed;
    const aimed = new Set(this.units.filter((u) => u.sel && u.order && u.order.type === "attack").map((u) => u.order.target));
    for (const u of this.units) {
      const alive = u.gone && !u.routing ? 0 : Math.min(u.nf, Math.ceil(this.alive(u) / u.ratio - 1e-6));
      const visible = u.gone ? 0 : alive;
      // павшие
      while (u.shown > visible) {
        u.shown--;
        if (!u.gone || u.hp <= 0) {
          const k = u.shown, x = u.fx[k], z = u.fz[k];
          d.position.set(x, this.H(x, z), z); d.rotation.set(0, Math.random() * 6.3, 0); d.scale.setScalar(u.kind === "ele" ? 3 : u.kind === "cav" ? 1.6 : 1); d.updateMatrix();
          M.corpse.setMatrixAt(this.corpseN % 3000, d.matrix);
          const cc = new THREE.Color(u.kind === "ele" ? 0x6b6b66 : this.colors[u.side]).multiplyScalar(0.45);
          M.corpse.setColorAt(this.corpseN % 3000, cc);
          this.corpseN++;
          M.corpse.instanceMatrix.needsUpdate = true;
          if (M.corpse.instanceColor) M.corpse.instanceColor.needsUpdate = true;
        }
      }
      const s = Math.sin(u.dir), c = Math.cos(u.dir);
      const figSp = (BASE_SPEED * u.spd * 1.5 + 2) * runDt;
      for (let k = 0; k < u.nf; k++) {
        const i = u.base + k;
        if (k >= u.shown) { d.scale.setScalar(0); d.position.set(0, -50, 0); d.updateMatrix(); this.setFig(u, i, d.matrix); continue; }
        const file = k % u.files, rank = Math.floor(k / u.files);
        let lx = (file - (u.files - 1) / 2) * u.sx, lz = ((u.ranks - 1) / 2 - rank) * u.sz;
        if (u.routing) { lx *= 2.2 + Math.sin(k * 7.3) * 0.8; lz *= 2.5 + Math.cos(k * 3.1); }
        else if (u.foes.length) { lx += Math.sin(this.t * 5 + k * 1.7) * 0.3; lz += 0.6 + Math.sin(this.t * 6 + k) * 0.35; }
        const tx = u.x + lx * c + lz * s, tz = u.z - lx * s + lz * c;
        const dx = tx - u.fx[k], dz = tz - u.fz[k], dist = Math.hypot(dx, dz);
        if (dist > 40) { u.fx[k] = tx; u.fz[k] = tz; }
        else if (dist > 0.01) { const v = Math.min(dist, figSp + dist * 2 * runDt); u.fx[k] += (dx / dist) * v; u.fz[k] += (dz / dist) * v; }
        const x = u.fx[k], z = u.fz[k];
        const bob = u.moving > 0.1 && runDt > 0 ? Math.abs(Math.sin(this.t * 10 + k)) * 0.12 : 0;
        d.position.set(x, this.H(x, z) + bob, z);
        d.rotation.set(0, u.routing ? u.dir + Math.PI * 0 : u.dir, 0);
        d.scale.setScalar(1);
        d.updateMatrix();
        this.setFig(u, i, d.matrix);
      }
      // подпись
      const el = this.labels.get(u);
      const p = !u.gone && this.screen(u.x, this.H(u.x, u.z) + (u.kind === "ele" ? 9 : 5), u.z);
      if (p) {
        el.style.display = "block"; el.style.left = p.x + "px"; el.style.top = p.y + "px";
        el.textContent = `${u.icon} ${this.alive(u)}${u.routing ? " · бегут" : u.climbing ? " · на стену!" : ""}`;
        el.classList.toggle("sel", !!u.sel); el.classList.toggle("rout", u.routing);
        el.classList.toggle("aim", this.aim === u); el.classList.toggle("tgt", aimed.has(u));
      } else el.style.display = "none";
      const card = this.cards.get(u);
      if (card) {
        card.classList.toggle("sel", !!u.sel); card.classList.toggle("rout", u.routing); card.classList.toggle("dead", u.gone);
        const bars = card.querySelectorAll(".bar i");
        bars[0].style.width = (100 * this.alive(u)) / u.men0 + "%";
        bars[1].style.width = Math.max(0, (100 * u.morale) / u.mor0) + "%";
      }
    }
    for (const k of ["body", "head", "helm", "shield", "spear", "horse", "rider", "rhead", "ele", "howdah"]) M[k].instanceMatrix.needsUpdate = true;
    // стрелы
    let ai = 0;
    this.arrows = this.arrows.filter((a) => (a.t += runDt) < a.T);
    for (const a of this.arrows) {
      const f = a.t / a.T, f2 = Math.min(1, f + 0.03);
      const P = (q) => [a.sx + (a.ex - a.sx) * q, a.sy + (a.ey - a.sy) * q + a.h * 4 * q * (1 - q), a.sz + (a.ez - a.sz) * q];
      const p1 = P(f), p2 = P(f2);
      d.position.set(p1[0], p1[1], p1[2]); d.scale.setScalar(1); d.rotation.set(0, 0, 0);
      d.lookAt(p2[0], p2[1], p2[2]); d.updateMatrix();
      M.arrow.setMatrixAt(ai++, d.matrix);
    }
    d.scale.setScalar(0); d.position.set(0, -50, 0); d.updateMatrix();
    for (let i = ai; i < Math.min(800, (this.lastArrows || 0)); i++) M.arrow.setMatrixAt(i, d.matrix);
    this.lastArrows = ai;
    M.arrow.instanceMatrix.needsUpdate = true;
    // маркеры приказов
    this.markers = this.markers.filter((m) => { m.t -= dt; m.m.material.opacity = Math.max(0, m.t); if (m.t <= 0) { this.scene.remove(m.m); return false; } return true; });
    // баланс сил
    const men = [0, 1].map((s) => this.units.filter((u) => u.side === s && this.active(u)).reduce((t, u) => t + this.alive(u), 0));
    if (this.siege) this.renderSiege(dt);
    const ba = $("bBalA");
    if (ba) ba.style.width = (100 * men[0]) / Math.max(1, men[0] + men[1]) + "%";
    renderer.render(this.scene, this.camera);
  }
  setFig(u, i, m) {
    const M = this.M;
    if (u.kind === "inf") {
      M.body.setMatrixAt(i, m); M.head.setMatrixAt(i, m); M.helm.setMatrixAt(i, m); M.shield.setMatrixAt(i, m);
      if (u.anti || u.cls === "levy") {
        if (u.pike) { const mm = m.clone(); mm.multiply(new THREE.Matrix4().makeScale(1, 1, 1.7)); M.spear.setMatrixAt(i, mm); }
        else M.spear.setMatrixAt(i, m);
      } else M.spear.setMatrixAt(i, this.zeroM || (this.zeroM = new THREE.Matrix4().makeScale(0, 0, 0)));
    } else if (u.kind === "cav") { M.horse.setMatrixAt(i, m); M.rider.setMatrixAt(i, m); M.rhead.setMatrixAt(i, m); }
    else { M.ele.setMatrixAt(i, m); M.howdah.setMatrixAt(i, m); }
  }

  // ---------- осада ----------
  buildCity() {
    const w = this.siege.walls, h = [0, 5, 8, 11][w], Zw = this.Zw, ds = this.defSign;
    this.wallH = h;
    const parts = [], seg = 10, thick = w === 1 ? 1.4 : 4;
    for (let x = -340; x < 340; x += seg) {
      const cx = x + seg / 2;
      if (Math.abs(cx) < 7) continue;
      const y = this.H(cx, Zw);
      parts.push(box(seg + 0.2, h + 3, thick, cx, y + (h + 3) / 2 - 3, Zw));
      if (w === 1) for (const k of [-4, -2, 0, 2, 4]) parts.push(new THREE.ConeGeometry(0.75, 1.6, 4).translate(cx + k, y + h + 0.8, Zw));
      else for (const k of [-3.3, 0, 3.3]) parts.push(box(1.5, 1.3, thick + 0.3, cx + k, y + h + 0.65, Zw));
    }
    const towers = w === 1 ? [-10, 10] : [-280, -210, -140, -70, -10, 10, 70, 140, 210, 280];
    for (const tx of towers) {
      const y = this.H(tx, Zw), th = h + (w === 1 ? 4 : 7);
      parts.push(box(w === 1 ? 5 : 9, th + 3, w === 1 ? 5 : 9, tx, y + (th + 3) / 2 - 3, Zw));
      if (w > 1) for (const k of [-3, 0, 3]) for (const kz of [-4, 4]) parts.push(box(1.5, 1.3, 1.3, tx + k, y + th + 0.65, Zw + kz));
    }
    this.wallTowers = towers.map((x) => ({ x, y: this.H(x, Zw) + h + (w === 1 ? 4 : 7), fireT: Math.random() }));
    const wallMat = new THREE.MeshLambertMaterial({ color: w === 1 ? 0x7a5532 : w === 2 ? 0xbdb092 : 0xa89f8a });
    this.scene.add(new THREE.Mesh(mergeGeometries(parts.map((g) => g.index ? g.toNonIndexed() : g)), wallMat));
    const gy = this.H(0, Zw);
    this.gateMesh = new THREE.Mesh(box(10.5, h * 0.85, 1, 0, gy + (h * 0.85) / 2, Zw), new THREE.MeshLambertMaterial({ color: 0x4a2f18 }));
    this.scene.add(this.gateMesh);
    // город за стенами
    const n = 90, bm = new THREE.InstancedMesh(new THREE.BoxGeometry(1, 1, 1).translate(0, 0.5, 0), new THREE.MeshLambertMaterial({ color: 0xe8dcc2 }), n);
    const rm = new THREE.InstancedMesh(new THREE.ConeGeometry(0.75, 1, 4).rotateY(Math.PI / 4).translate(0, 0.5, 0), new THREE.MeshLambertMaterial({ color: 0x9a4a2c }), n);
    const d = new THREE.Object3D();
    for (let i = 0; i < n; i++) {
      const x = (Math.random() - 0.5) * 480, z = Zw + ds * (70 + Math.random() * 170);
      const sx = 6 + Math.random() * 6, sz = 6 + Math.random() * 6, sh = 4 + Math.random() * 4, y = this.H(x, z);
      d.position.set(x, y, z); d.rotation.set(0, (Math.random() - 0.5) * 0.3, 0); d.scale.set(sx, sh, sz); d.updateMatrix(); bm.setMatrixAt(i, d.matrix);
      d.position.set(x, y + sh, z); d.scale.set(sx * 1.05, 2.5, sz * 1.05); d.updateMatrix(); rm.setMatrixAt(i, d.matrix);
    }
    this.scene.add(bm); this.scene.add(rm);
    const tz = Zw + ds * 150, ty = this.H(0, tz);
    const temple = new THREE.Mesh(mergeGeometries([box(30, 2, 18, 0, ty + 1, tz), box(26, 9, 14, 0, ty + 6.5, tz)]), new THREE.MeshLambertMaterial({ color: 0xf2ecdc }));
    const roof = new THREE.Mesh(new THREE.ConeGeometry(17, 5, 4).rotateY(Math.PI / 4).scale(1, 1, 0.6).translate(0, ty + 13.5, tz), new THREE.MeshLambertMaterial({ color: 0xb05a35 }));
    this.scene.add(temple); this.scene.add(roof);
    this.ladders = new THREE.InstancedMesh(box(0.9, h + 2.5, 0.25, 0, (h + 2.5) / 2, 0), new THREE.MeshLambertMaterial({ color: 0x8a6a3c }), 90);
    this.ladders.frustumCulled = false;
    this.scene.add(this.ladders);
  }
  buildEngines() {
    const e = this.siege.equip, as = -this.defSign;
    const wood = new THREE.MeshLambertMaterial({ color: 0x6b4a2a }), dark = new THREE.MeshLambertMaterial({ color: 0x4a3018 });
    if (e >= 1) {
      const g = new THREE.Group();
      g.add(new THREE.Mesh(box(3.4, 2.4, 8, 0, 1.6, 0), wood));
      g.add(new THREE.Mesh(new THREE.ConeGeometry(2.8, 1.8, 4).rotateY(Math.PI / 4).scale(1, 1, 2.2).translate(0, 3.7, 0), dark));
      g.add(new THREE.Mesh(new THREE.CylinderGeometry(0.4, 0.5, 9, 8).rotateX(Math.PI / 2).translate(0, 1.4, 1), new THREE.MeshLambertMaterial({ color: 0x8a6a3c })));
      this.scene.add(g);
      this.engines.push({ type: "ram", x: 0, z: as * 80, mesh: g, spd: 5 });
    }
    if (e >= 2) for (const x of [-80, 80]) {
      const th = this.wallH + 6, g = new THREE.Group();
      g.add(new THREE.Mesh(box(6, th, 6, 0, th / 2, 0), wood));
      g.add(new THREE.Mesh(box(6.4, 0.6, 6.4, 0, th * 0.35, 0), dark));
      g.add(new THREE.Mesh(box(6.4, 0.6, 6.4, 0, th * 0.7, 0), dark));
      g.add(new THREE.Mesh(box(4, 0.4, 3, 0, this.wallH + 0.5, 4), dark));
      this.scene.add(g);
      this.engines.push({ type: "tower", x, z: as * 82, mesh: g, spd: 4, docked: false });
    }
    $("bHelp").innerHTML = "Осада! Щелчок по врагу — атаковать<br>Пехота: ПКМ за стену — полезет по лестницам<br>" + (e >= 1 ? "Таран сам идёт к воротам — после них войдёт конница<br>" : "Тарана нет — только лестницы<br>") + (e >= 2 ? "Осадные башни сами подъедут к стене — там лезть быстрее<br>" : "") + "Башни стен стреляют по нападающим<br>WASD — камера · колесо — приблизить · Пробел — пауза";
  }
  siegeStep(dt) {
    const as = -this.defSign;
    for (const e of this.engines) {
      if (e.done) continue;
      const tz = this.Zw + as * (e.type === "ram" ? 6 : 5.5);
      const dz = tz - e.z, d = Math.abs(dz);
      if (d > 0.5) e.z += Math.sign(dz) * Math.min(d, e.spd * dt);
      else if (e.type === "tower") { e.docked = true; e.done = true; this.flash("Осадная башня у стены!"); }
      else if (!this.gateOpen) {
        this.gateHp -= 20 * dt;
        if (this.gateHp <= 0) { this.gateOpen = true; this.gateMesh.visible = false; e.done = true; this.flash("Ворота пали!"); }
      }
    }
    // башни стен стреляют
    for (const t of this.wallTowers) {
      let tgt = null, bd = 85;
      for (const u of this.units) {
        if (u.side !== this.attSide || u.gone || u.hp <= 0) continue;
        if (this.wside(u.z) === this.defSign) continue;
        const d = Math.hypot(u.x - t.x, u.z - this.Zw);
        if (d < bd) { bd = d; tgt = u; }
      }
      if (!tgt) continue;
      const k = 0.6 / (1 + tgt.def * 0.25);
      tgt.hp -= k * dt; tgt.dmgIn = (tgt.dmgIn || 0) + k * dt;
      t.fireT -= dt;
      if (t.fireT <= 0) {
        t.fireT = 0.5;
        for (let i = 0; i < 2; i++) {
          const b = Math.floor(Math.random() * Math.max(1, Math.min(tgt.shown, tgt.nf)));
          const ex = tgt.fx[b], ez = tgt.fz[b], dd = Math.hypot(ex - t.x, ez - this.Zw);
          if (this.arrows.length > 790) this.arrows.shift();
          this.arrows.push({ sx: t.x, sy: t.y, sz: this.Zw, ex, ey: this.H(ex, ez) + 0.5, ez, t: 0, T: 0.4 + dd / 90, h: dd * 0.12 });
        }
      }
    }
  }
  flash(text) {
    const m = $("bMsg");
    m.style.display = "block"; m.innerHTML = `<b>${text}</b>`;
    clearTimeout(this.flashT);
    this.flashT = setTimeout(() => { if (this.phase !== "end") m.style.display = "none"; }, 2500);
  }
  siegeAI(dt) {
    const mine = this.units.filter((u) => u.side === 1 && this.active(u));
    const enemies = this.units.filter((u) => u.side === 0 && this.active(u));
    for (const u of mine) {
      u.aiT -= dt;
      if (u.aiT > 0) continue;
      u.aiT = 0.7 + Math.random() * 0.4;
      if (u.rng && u.ammo > 0) { const t = this.nearestEnemy(u, 1e9); if (t) u.order = { type: "attack", target: t }; continue; }
      if (this.defSide === 1) {
        let best = null, bd = 130;
        for (const e of enemies) {
          if (this.wside(e.z) !== this.defSign && !e.climbing) continue;
          const d = Math.hypot(e.x - u.x, e.z - u.z);
          if (d < bd) { bd = d; best = e; }
        }
        if (best) u.order = { type: "attack", target: best };
        else if (u.order && u.order.type === "attack") u.order = null;
      } else {
        if (u.kind !== "inf" && !this.gateOpen) { if (!u.order) u.order = { type: "move", x: u.x, z: this.Zw - this.defSign * 45, dir: this.defSign > 0 ? 0 : Math.PI }; continue; }
        const t = this.nearestEnemy(u, 1e9);
        if (t && (!u.order || u.order.type !== "attack" || u.order.target.gone || u.order.target.routing)) u.order = { type: "attack", target: t };
      }
    }
  }
  renderSiege() {
    for (const e of this.engines) {
      e.mesh.position.set(e.x, this.H(e.x, e.z), e.z);
      e.mesh.rotation.y = this.defSign > 0 ? 0 : Math.PI;
    }
    const d = this.dummy || (this.dummy = new THREE.Object3D());
    let n = 0;
    for (const u of this.units) {
      if (!u.climbing || u.gone) continue;
      const ws = this.wside(u.z), face = this.Zw + ws * 2.6;
      for (const k of [-0.33, 0, 0.33]) {
        if (n >= 90) break;
        const x = u.x + k * u.w;
        d.position.set(x, this.H(x, face), face); d.rotation.set(-ws * 0.22, 0, 0); d.scale.setScalar(1); d.updateMatrix();
        this.ladders.setMatrixAt(n++, d.matrix);
      }
    }
    d.scale.setScalar(0); d.updateMatrix();
    for (let i = n; i < 90; i++) this.ladders.setMatrixAt(i, d.matrix);
    this.ladders.instanceMatrix.needsUpdate = true;
    const tm = $("bTimer");
    if (tm && this.phase === "fight") { const left = Math.max(0, this.siegeLimit - this.ft); tm.textContent = `⏳ ${Math.floor(left / 60)}:${String(Math.floor(left % 60)).padStart(2, "0")}${this.gateOpen ? " · ворота открыты" : ` · ворота ${Math.max(0, Math.round((100 * this.gateHp) / this.gateHp0))}%`}`; }
  }

  // ---------- итог ----------
  finish(winnerSide, retreat) {
    if (this.phase === "end") return;
    this.phase = "end";
    const playerWon = winnerSide === 0;
    const res = { 0: [], 1: [] };
    const bySide = [this.pSide, this.eSide];
    const rows = [];
    bySide.forEach((side, si) => {
      side.units.forEach((src, idx) => {
        const u = this.units.find((x) => x.side === si && x.idx === idx);
        let men = u ? Math.max(0, Math.round(this.alive(u))) : src.men;
        if (u && si !== winnerSide && (u.routing || retreat)) men = Math.round(men * (retreat ? 0.8 : 0.75));
        res[si].push(men);
      });
      const before = side.units.reduce((t, u) => t + u.men, 0), after = res[si].reduce((t, v) => t + v, 0);
      rows.push(`<tr><td style="color:${this.colors[si]}">■ ${side.name}</td><td>${before}</td><td>${after}</td><td>${before - after}</td></tr>`);
    });
    $("bMsg").style.display = "block";
    $("bMsg").innerHTML = `<h2 style="margin:4px 0;color:${playerWon ? "#9be29b" : "#ff9b8a"}">${retreat ? "Вы отступили" : playerWon ? "Победа!" : "Поражение"}</h2>
      <table class="t"><tr><th></th><th>Было</th><th>Осталось</th><th>Потери</th></tr>${rows.join("")}</table>
      <button class="primary" id="bBack" style="margin-top:10px">Вернуться на карту</button>`;
    $("bBack").onclick = () => {
      this.close();
      const attackerIsPlayer = this.cfg.player === "a";
      const attackerWon = attackerIsPlayer ? playerWon : !playerWon;
      this.done({ won: attackerWon, a: attackerIsPlayer ? res[0] : res[1], d: attackerIsPlayer ? res[1] : res[0] });
    };
  }
  close() {
    this.closed = true;
    cancelAnimationFrame(this.raf);
    this.unbind();
    this.scene.traverse((o) => { if (o.material) o.material.dispose(); if (o.geometry && !Object.values(G).includes(o.geometry)) o.geometry.dispose(); });
    if (this.canvas.parentNode) this.canvas.parentNode.removeChild(this.canvas);
    $("bLabels").innerHTML = ""; $("bCards").innerHTML = ""; $("bMsg").style.display = "none";
    clearTimeout(this.flashT);
    $("bHelp").innerHTML = "ЛКМ — выбрать отряд (рамкой — несколько)<br>Щелчок по врагу — атаковать · ПКМ по земле — идти<br>WASD / стрелки — камера · колесо — приблизить<br>Q / E — повернуть · Ctrl+A — все войска<br>Пробел — пауза";
    document.querySelectorAll(".screen").forEach((s) => s.classList.toggle("on", this.prevScreen.includes(s.id)));
  }
}
