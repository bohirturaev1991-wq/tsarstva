// «Царства древности» — кампания на карте мира
import * as d3 from "d3";
import * as topojson from "topojson";
import { CLASSES, CULTURES, FACTIONS, PROVS, FILLERS, REGIONS, SHIPS, NAVIES, SEAS, SEA_LINKS, STRAITS, FLEET_START, WALLS, TRAITS, GEN_NAMES, GEN_NAME_OVERRIDE, HIST_GENERALS, HIST_REL, HIST_ALLIANCES, GOODS, PROV_GOODS, HIST_TRADE, MARKETS } from "./data.js";
import { runBattle } from "./battle.js";
import { runNaval } from "./naval.js";

const $ = (id) => document.getElementById(id);
const FK = Object.fromEntries(FACTIONS.map((f) => [f.key, f]));
const SAVE = "tsarstva-save-v3";
const MAX_UNITS = 20, MAX_SHIPS = 14, FLEET_MP = 3;
const W = 4200;
let H = 2000;
let landPath, cells = [], P = [], NB = [], PS = [], PORT = [], ADJ = [], SEA = [], seaCells = [], seaDel, EDGES = [], hitCtx, fillPattern;
let S = null;
let view = { x: 0, y: 0, k: 0.5 };
let sel = { prov: -1, army: null, fleet: null, sea: -1 };
let tg = { prov: new Map(), sea: new Map() }; // цели хода: индекс → действие
let hover = { prov: -1, sea: -1 };
let busy = false, aiRunning = false, showPaths = false;

const rnd = (a, b) => a + Math.random() * (b - a);
const pick = (arr) => arr[Math.floor(Math.random() * arr.length)];
const clamp = (v, a, b) => Math.max(a, Math.min(b, v));
const fmtYear = (y) => (y < 0 ? `${-y} г. до н. э.` : `${y} г. н. э.`);
const esc = (s) => String(s).replace(/[&<>"]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" }[c]));

function haversine(a, b) {
  const R = 6371, r = Math.PI / 180;
  const dLat = (b.lat - a.lat) * r, dLon = (b.lon - a.lon) * r;
  const h = Math.sin(dLat / 2) ** 2 + Math.cos(a.lat * r) * Math.cos(b.lat * r) * Math.sin(dLon / 2) ** 2;
  return 2 * R * Math.asin(Math.sqrt(h));
}
function mix(c1, c2, t) {
  const a = d3.rgb(c1), b = d3.rgb(c2);
  return d3.rgb(a.r + (b.r - a.r) * t, a.g + (b.g - a.g) * t, a.b + (b.b - a.b) * t).formatHex();
}
const PASTEL = Object.fromEntries(FACTIONS.map((f) => [f.key, mix(f.color, "#efe4c6", 0.42)]));

// ---------------- география ----------------
async function initGeo() {
  const topo = await fetch("https://cdn.jsdelivr.net/npm/world-atlas@2/land-50m.json").then((r) => r.json());
  const land = topojson.feature(topo, topo.objects.land);
  const box = { type: "MultiPoint", coordinates: [[-11, 4], [113, 61], [-11, 61], [113, 4]] };
  const proj = d3.geoMercator().fitWidth(W, box);
  const gp = d3.geoPath(proj);
  H = Math.ceil(gp.bounds(box)[1][1]);
  landPath = new Path2D(gp(land));
  hitCtx = document.createElement("canvas").getContext("2d");
  const landAt = (x, y) => hitCtx.isPointInPath(landPath, x, y);

  // суша
  const pts = PROVS.map((p) => proj([p[2], p[1]])).concat(FILLERS.map((f) => proj([f[1], f[0]])));
  const del = d3.Delaunay.from(pts);
  const vor = del.voronoi([-200, -200, W + 200, H + 200]);
  cells = pts.map((_, i) => new Path2D(vor.renderCell(i)));
  P = PROVS.map((p, i) => ({ i, name: p[0], lat: p[1], lon: p[2], x: pts[i][0], y: pts[i][1], w: p[4], owner0: p[3] }));
  P.find = (x, y) => del.find(x, y);
  const cc = vor.circumcenters, he = del.halfedges, tri = del.triangles;
  EDGES = [];
  for (let e = 0; e < he.length; e++) {
    const o = he[e];
    if (o < e) continue;
    const i = tri[e], j = tri[e % 3 === 2 ? e - 2 : e + 1];
    if (i >= P.length && j >= P.length) continue;
    const t1 = Math.floor(e / 3), t2 = Math.floor(o / 3);
    EDGES.push({ i, j, x1: cc[2 * t1], y1: cc[2 * t1 + 1], x2: cc[2 * t2], y2: cc[2 * t2 + 1] });
  }
  // соседство по суше: путь не должен идти через море больше ~45 км
  const seaRun = (a, b) => {
    const km = haversine(a, b), n = Math.max(8, Math.ceil(km / 6));
    let run = 0, best = 0;
    for (let s = 1; s < n; s++) {
      const t = s / n;
      if (!landAt(a.x + (b.x - a.x) * t, a.y + (b.y - a.y) * t)) { run++; best = Math.max(best, run); } else run = 0;
    }
    return (best * km) / n;
  };
  NB = P.map(() => []);
  const link = (i, j) => { if (!NB[i].includes(j)) NB[i].push(j); if (!NB[j].includes(i)) NB[j].push(i); };
  for (const p of P) for (const j of del.neighbors(p.i)) if (j < P.length && j > p.i && haversine(p, P[j]) < 950 && seaRun(p, P[j]) <= 45) link(p.i, j);
  for (const [a, b] of STRAITS) { const i = P.findIndex((p) => p.name === a), j = P.findIndex((p) => p.name === b); if (i >= 0 && j >= 0) link(i, j); }

  // моря
  const sp = SEAS.map((s) => proj([s[2], s[1]]));
  seaDel = d3.Delaunay.from(sp);
  const sv = seaDel.voronoi([-200, -200, W + 200, H + 200]);
  seaCells = sp.map((_, i) => new Path2D(sv.renderCell(i)));
  SEA = SEAS.map((s, i) => ({ i, name: s[0], x: sp[i][0], y: sp[i][1], nb: [], coast: [] }));
  for (const [a, b] of SEA_LINKS) { SEA[a].nb.push(b); SEA[b].nb.push(a); }
  // приморские провинции и гавани
  PS = P.map(() => []); PORT = P.map(() => null);
  for (const p of P) {
    for (const r of [8, 16, 28, 45]) {
      for (let a = 0; a < 24; a++) {
        const x = p.x + r * Math.cos((a / 24) * Math.PI * 2), y = p.y + r * Math.sin((a / 24) * Math.PI * 2);
        if (landAt(x, y)) continue;
        const z = seaDel.find(x, y);
        if (!PS[p.i].includes(z)) PS[p.i].push(z);
        if (!PORT[p.i]) PORT[p.i] = [x, y];
      }
    }
    for (const z of PS[p.i]) SEA[z].coast.push(p.i);
  }

  // граф торговых путей: провинции, затем моря; перевозка по морю в 2,5 раза дешевле
  ADJ = [...P, ...SEA].map(() => []);
  const road = (u, v, km) => { ADJ[u].push([v, km]); ADJ[v].push([u, km]); };
  const seaLL = SEAS.map((s) => ({ lat: s[1], lon: s[2] }));
  for (const p of P) {
    for (const j of NB[p.i]) if (j > p.i) road(p.i, j, haversine(p, P[j]));
    for (const z of PS[p.i]) road(p.i, P.length + z, 60 + haversine(p, seaLL[z]) * 0.4);
  }
  for (const [a, b] of SEA_LINKS) road(P.length + a, P.length + b, haversine(seaLL[a], seaLL[b]) * 0.4);

  const pc = document.createElement("canvas"); pc.width = pc.height = 12;
  const g = pc.getContext("2d");
  g.fillStyle = "#e2d6b2"; g.fillRect(0, 0, 12, 12);
  g.strokeStyle = "#d3c49c"; g.lineWidth = 1; g.beginPath(); g.moveTo(0, 12); g.lineTo(12, 0); g.stroke();
  fillPattern = hitCtx.createPattern(pc, "repeat");
}

// ---------------- войска ----------------
const rosterOf = (f) => CULTURES[FK[f].culture].concat(FK[f].extra);
function statsOf(f, u) { const r = rosterOf(f)[u.r]; return { ...CLASSES[u.c], ...((r && r[2]) || {}) }; }
function makeUnit(f, ri, frac = 1) {
  const [n, c, ov] = rosterOf(f)[ri];
  const s = { ...CLASSES[c], ...(ov || {}) };
  return { n, c, r: ri, men: Math.round(s.men * frac), max: s.men };
}
function unitPower(f, u) { const s = statsOf(f, u); return u.men * (s.hp || 1) * (s.atk + s.def + (s.rng || 0) * 1.5 + (s.cha || 0) * 0.4) / 10; }
const unitsPower = (f, us) => us.reduce((t, u) => t + unitPower(f, u), 0);
function icon(c) {
  return { levy: "🪓", spear: "🔱", pike: "🔱", inf: "⚔️", heavy: "🛡️", fanatic: "🔥", skirm: "🎯", sling: "🎯", archer: "🏹", xbow: "🏹", lcav: "🐎", hcav: "🐎", cata: "🐴", ha: "🏇", camel: "🐪", chariot: "🛞", eleph: "🐘" }[c] || "⚔️";
}
function costOf(f, ri) { const [, c, ov] = rosterOf(f)[ri]; return (ov && ov.cost) || CLASSES[c].cost; }
function genArmy(f, n) {
  const ro = rosterOf(f);
  const cats = { melee: [], miss: [], cav: [], ele: [] };
  ro.forEach(([, c], i) => {
    const s = CLASSES[c];
    if (s.kind === "ele") cats.ele.push(i); else if (s.kind === "cav") cats.cav.push(i); else if (s.rng) cats.miss.push(i); else cats.melee.push(i);
  });
  const weighted = (list) => {
    const ws = list.map((i) => 1000 / costOf(f, i));
    let t = Math.random() * ws.reduce((a, b) => a + b, 0);
    for (let k = 0; k < list.length; k++) { t -= ws[k]; if (t <= 0) return list[k]; }
    return list[0];
  };
  const out = [];
  for (let k = 0; k < n; k++) {
    let cat = k % 4 === 0 || k % 4 === 2 ? "melee" : k % 4 === 1 ? "miss" : "cav";
    if (!cats[cat].length) cat = cats.melee.length ? "melee" : cats.cav.length ? "cav" : "miss";
    if (k === 7 && cats.ele.length) cat = "ele";
    out.push(makeUnit(f, weighted(cats[cat])));
  }
  return out;
}
function garrison(pi) {
  const f = S.prov[pi].o, ro = rosterOf(f);
  const n = 1 + Math.ceil(P[pi].w / 2) + S.prov[pi].lvl;
  const base = [];
  ro.forEach(([, c], i) => { if (CLASSES[c].kind === "inf" && CLASSES[c].cost <= 450) base.push(i); });
  const us = [];
  for (let k = 0; k < n; k++) us.push({ ...makeUnit(f, base[k % base.length] ?? 0, 0.8), garrison: true });
  return us;
}

// ---------------- полководцы ----------------
function genName(f) {
  const N = GEN_NAMES[GEN_NAME_OVERRIDE[f] || FK[f].culture];
  if (N.last) return `${pick(N.first)} ${pick(N.last)}`;
  if (N.son) { const a = pick(N.first); let b = pick(N.first); if (b === a) b = pick(N.first); return `${a}, сын ${gent(b)}`; }
  return pick(N.first);
}
function gent(n) {
  if (/[йь]$/.test(n)) return n.slice(0, -1) + "я";
  if (/[кгх]а$/.test(n)) return n.slice(0, -1) + "и";
  if (/а$/.test(n)) return n.slice(0, -1) + "ы";
  if (/я$/.test(n)) return n.slice(0, -1) + "и";
  return n + "а";
}
function newGeneral(f, stars = 1) {
  const traits = [];
  if (Math.random() < 0.35) traits.push(pick(["tactic", "stead", "loved", "engineer", "cunning", "reckless", "hesitant"]));
  return { name: genName(f), stars, age: Math.round(rnd(24, 42)), traits, xp: 0 };
}
function histGeneral(f) { const h = HIST_GENERALS[f]; return h ? { name: h[0], stars: h[1], age: h[2], traits: h[3].slice(), xp: 0, hist: 1 } : newGeneral(f, 2); }
const has = (g, t) => !!g && g.traits.includes(t);
function genMult(g, attacking) {
  if (!g) return 0.95;
  return 1 + 0.04 * (g.stars - 1) + (has(g, "tactic") ? 0.1 : 0) + (has(g, "reckless") ? 0.08 : 0) - (has(g, "hesitant") ? 0.1 : 0) + (attacking && has(g, "cunning") ? 0.15 : 0);
}
const armyPower = (a, attacking) => unitsPower(a.f, a.units) * genMult(a.gen, attacking);
const bestGen = (armies) => armies.map((x) => x.gen).filter(Boolean).sort((x, y) => y.stars - x.stars)[0] || null;
const stars = (g) => (g ? "★".repeat(g.stars) + "☆".repeat(5 - g.stars) : "");
function genTitle(g) { return g ? g.traits.map((t) => TRAITS[t][0] + " — " + TRAITS[t][1]).join("\n") : ""; }
function ageStr(n) { const d = n % 10, h = n % 100; return n + (d === 1 && h !== 11 ? " год" : d >= 2 && d <= 4 && (h < 12 || h > 14) ? " года" : " лет"); }
function genHtml(g) {
  if (!g) return `<span class=muted>нет полководца</span>`;
  return `<b>${esc(g.name)}</b> <span style="color:#ffd75e">${stars(g)}</span> <span class=muted>${ageStr(g.age)}</span>${g.traits.length ? `<div class=muted style="margin-top:2px">${g.traits.map((t) => `<span title="${esc(TRAITS[t][1])}" style="border-bottom:1px dotted #a98">${TRAITS[t][0]}</span>`).join(" · ")}</div>` : ""}`;
}
// опыт после боя; возвращает текст для журнала
function genAfter(a, won, killed) {
  const g = a && a.gen;
  if (!g) return "";
  if (killed) { a.gen = null; return `${g.name} погиб в бою`; }
  if (won) {
    g.xp++;
    let note = "";
    if (g.stars < 5 && g.xp >= g.stars * 2) { g.stars++; g.xp = 0; note = `${g.name} получает звезду (${g.stars}★)`; }
    if (Math.random() < 0.2 && g.traits.length < 3) {
      const t = pick(["tactic", "stead", "loved", "engineer", "cunning"].filter((x) => !g.traits.includes(x)));
      if (t) { g.traits = g.traits.filter((x) => x !== "hesitant"); g.traits.push(t); note += `${note ? "; " : ""}${g.name}: новая черта «${TRAITS[t][0]}»`; }
    }
    return note;
  }
  if (Math.random() < 0.15 && !g.traits.includes("hesitant") && !g.traits.includes("stead")) { g.traits.push("hesitant"); return `${g.name} пал духом: «Нерешительный»`; }
  return "";
}
function mergeGen(into, from) { if (from.gen && (!into.gen || from.gen.stars > into.gen.stars)) into.gen = from.gen; }
function newArmy(f, p, units, moved) { const a = { id: S.nextId++, f, p, units, moved, fleet: null, gen: newGeneral(f) }; S.armies.push(a); return a; }
function packSide(f, us, gen) {
  const list = us.map((u) => ({ name: u.n, cls: u.c, icon: icon(u.c), men: u.men, ...statsOf(f, u) }));
  if (gen) list.push({ name: "⭐ " + gen.name, cls: "hcav", icon: "⭐", ...CLASSES.hcav, men: 30, mor: 11, gen: true });
  return { name: FK[f].name, color: FK[f].color, units: list, gen: gen ? { stars: gen.stars, traits: gen.traits } : null };
}

// после боя: опыт/гибель полководца; genMen — сколько осталось от его отряда (3D) или undefined
function genReport(a, won, genMen, playerSide) {
  if (!a || !a.gen) return;
  const name = a.gen.name;
  const killed = genMen !== undefined ? genMen <= 0 : (!won && (Math.random() < 0.08 || !a.units.length));
  const note = genAfter(a, won, killed);
  if (note && (a.f === S.player || playerSide)) log(note, a.f === S.player ? (killed ? "war" : "good") : "");
  if (killed && a.units.length && a.f !== S.player) a.gen = newGeneral(a.f);
  if (killed && a.f === S.player && a.units.length) { a.gen = newGeneral(a.f); log(`Армию возглавил ${a.gen.name}`, ""); }
  void name;
}

// ---------------- корабли ----------------
const navyOf = (f) => NAVIES[FK[f].culture] || [];
function shipStats(f, sh) { const r = navyOf(f)[sh.r]; return { ...SHIPS[sh.c], ...((r && r[2]) || {}) }; }
function makeShip(f, ri) { const [n, c, ov] = navyOf(f)[ri]; const s = { ...SHIPS[c], ...(ov || {}) }; return { n, c, r: ri, hp: s.hull, max: s.hull }; }
function shipCost(f, ri) { const [, c, ov] = navyOf(f)[ri]; return (ov && ov.cost) || SHIPS[c].cost; }
function shipPower(f, sh) { const s = shipStats(f, sh); return (sh.hp / sh.max) * (s.hull * 0.3 + s.crew * 0.5 + s.ram * 6 + s.board * 6 + s.rng * 8); }
const shipsPower = (f, ss) => ss.reduce((t, s) => t + shipPower(f, s), 0);
function genFleet(f, n) {
  const nv = navyOf(f), out = [];
  for (let k = 0; k < n; k++) {
    const ws = nv.map((_, i) => 1000 / shipCost(f, i));
    let t = Math.random() * ws.reduce((a, b) => a + b, 0), ri = 0;
    for (let i = 0; i < nv.length; i++) { t -= ws[i]; if (t <= 0) { ri = i; break; } }
    out.push(makeShip(f, ri));
  }
  return out;
}

// ---------------- состояние ----------------
const provsOf = (f) => S.prov.map((p, i) => (p.o === f ? i : -1)).filter((i) => i >= 0);
const armiesOf = (f) => S.armies.filter((a) => a.f === f);
const armiesAt = (pi) => S.armies.filter((a) => a.p === pi);
const fleetsOf = (f) => S.fleets.filter((x) => x.f === f);
const fleetById = (id) => S.fleets.find((x) => x.id === id);
const armyById = (id) => S.armies.find((x) => x.id === id);
const warKey = (a, b) => (a < b ? a + "|" + b : b + "|" + a);
const atWar = (a, b) => a !== b && S.wars[warKey(a, b)] !== undefined;
const warsOf = (f) => Object.keys(S.wars).filter((k) => k.split("|").includes(f)).map((k) => k.split("|").find((x) => x !== f));
const alive = (f) => S.prov.some((p) => p.o === f);
function factionPower(f) {
  return armiesOf(f).reduce((t, a) => t + unitsPower(f, a.units), 0) + fleetsOf(f).reduce((t, x) => t + shipsPower(f, x.ships) * 0.5, 0) + provsOf(f).length * 40;
}
function upkeep(f) {
  let up = 0;
  for (const a of armiesOf(f)) for (const u of a.units) up += costOf(f, u.r) * 0.08;
  for (const x of fleetsOf(f)) for (const s of x.ships) up += shipCost(f, s.r) * 0.08;
  return up;
}
function neighborFactions(f) {
  const set = new Set();
  for (const i of provsOf(f)) {
    for (const j of NB[i]) if (S.prov[j].o !== f) set.add(S.prov[j].o);
    if (fleetsOf(f).length) for (const z of PS[i]) for (const j of SEA[z].coast) if (S.prov[j].o !== f) set.add(S.prov[j].o);
  }
  return [...set];
}
function log(text, cls = "") {
  S.log.unshift({ t: `${fmtYear(S.year)}: ${text}`, cls });
  S.log.length = Math.min(S.log.length, 80);
  renderLog();
}
// ---------------- дипломатия ----------------
const rel = (a, b) => S.rel[warKey(a, b)] ?? 0;
function addRel(a, b, d) { const k = warKey(a, b); S.rel[k] = clamp((S.rel[k] ?? 0) + d, -100, 100); }
const allied = (a, b) => a !== b && S.ally[warKey(a, b)] !== undefined;
const trading = (a, b) => a !== b && S.trade[warKey(a, b)] !== undefined;
const partners = (obj, f) => Object.keys(obj).filter((k) => k.split("|").includes(f)).map((k) => k.split("|").find((x) => x !== f));
const alliesOf = (f) => partners(S.ally, f);
const tradersOf = (f) => partners(S.trade, f);
function relName(v) { return v <= -50 ? "враждебные" : v <= -15 ? "холодные" : v < 15 ? "ровные" : v < 50 ? "добрые" : "дружественные"; }
function relColor(v) { return v <= -50 ? "#ff7b6b" : v <= -15 ? "#f0b070" : v < 15 ? "#ddd" : v < 50 ? "#b5e08a" : "#7be07b"; }
const involves = (...fs) => fs.includes(S.player);
const relevant = (...fs) => involves(...fs) || fs.some((f) => atWar(S.player, f) || allied(S.player, f) || neighborFactions(S.player).includes(f));
function makeAlliance(a, b) {
  S.ally[warKey(a, b)] = S.year;
  if (!trading(a, b)) S.trade[warKey(a, b)] = S.year;
  addRel(a, b, 10);
  if (relevant(a, b)) log(`Союз: ${FK[a].name} и ${FK[b].name}`, involves(a, b) ? "good" : "");
}
function breakAlliance(a, b, why) {
  if (!allied(a, b)) return;
  delete S.ally[warKey(a, b)];
  addRel(a, b, -25);
  if (relevant(a, b)) log(`Союз ${FK[a].name} и ${FK[b].name} распался${why ? ": " + why : ""}`, involves(a, b) ? "war" : "");
}
async function declareWar(a, b, opts = {}) {
  if (atWar(a, b) || a === b) return;
  const treach = allied(a, b);
  delete S.ally[warKey(a, b)]; delete S.trade[warKey(a, b)];
  S.wars[warKey(a, b)] = S.year;
  addRel(a, b, -40);
  log(`Война: ${FK[a].name} против державы ${FK[b].name}`, involves(a, b) ? "war" : "");
  if (treach) {
    for (const f of FACTIONS) if (f.key !== a && f.key !== b && alive(f.key)) addRel(a, f.key, -10);
    log(`Вероломство: ${FK[a].name} нарушила союз — все державы доверяют ей меньше`, involves(a, b) ? "war" : "");
  }
  if (opts.noCall) return;
  // союзники того, на кого напали, зовутся на помощь
  for (const c of alliesOf(b)) {
    if (c === a || atWar(c, a) || !alive(c)) continue;
    if (allied(c, a)) continue; // в союзе с обеими — остаётся в стороне
    if (c === S.player) {
      const ok = await modal(`<h2>Союзник просит помощи</h2><p>На вашего союзника <b>${esc(FK[b].name)}</b> напала держава <b>${esc(FK[a].name)}</b> (сила ${Math.round(factionPower(a))}, ваша ${Math.round(factionPower(S.player))}).</p><p>Вступить в войну на стороне союзника?</p><p class=muted>Отказ разорвёт союз и испортит отношения.</p>`,
        [{ t: "Отказать", v: false }, { t: "⚔ Вступить в войну", v: true, cls: "danger" }]);
      if (ok) { await declareWar(c, a, { noCall: true }); addRel(c, b, 10); } else breakAlliance(c, b, "отказ помочь в войне");
    } else {
      const yes = rel(c, b) >= 55 || (rel(c, a) < 0 && Math.random() < 0.7) || Math.random() < 0.45;
      if (yes) {
        await declareWar(c, a, { noCall: true }); addRel(c, b, 10);
        if (a === S.player) await modal(`<h2>В войну вступил союзник врага</h2><p>Держава <b>${esc(FK[c].name)}</b> — союзник державы ${esc(FK[b].name)} — объявила вам войну.</p>`, [{ t: "Понятно", cls: "danger" }]);
      } else breakAlliance(c, b, "отказ помочь в войне");
    }
  }
}
function makePeace(a, b) {
  delete S.wars[warKey(a, b)];
  S.rel[warKey(a, b)] = Math.max(rel(a, b), -40) + 10;
  log(`Мир: ${FK[a].name} и ${FK[b].name}`, involves(a, b) ? "good" : "");
}
function initDiplomacy() {
  S.rel = {}; S.ally = {}; S.trade = {}; S.dipT = {};
  for (const [a, b, v] of HIST_REL) if (FK[a] && FK[b]) S.rel[warKey(a, b)] = v;
  for (const [a, b] of HIST_ALLIANCES) if (FK[a] && FK[b]) { S.ally[warKey(a, b)] = S.year; S.trade[warKey(a, b)] = S.year; }
  for (const [a, b] of HIST_TRADE) if (FK[a] && FK[b] && !atWar(a, b)) { S.trade[warKey(a, b)] = S.year; S.rel[warKey(a, b)] = Math.max(15, rel(a, b)); }
  for (const p of P) if (MARKETS.includes(p.name)) S.prov[p.i].mkt = 1;
}
// раз в год: отношения меняются от событий
function driftRelations() {
  const fs = FACTIONS.map((f) => f.key).filter(alive);
  const wars = Object.fromEntries(fs.map((f) => [f, new Set(warsOf(f))]));
  const nbs = Object.fromEntries(fs.map((f) => [f, new Set(neighborFactions(f))]));
  for (let i = 0; i < fs.length; i++) for (let j = i + 1; j < fs.length; j++) {
    const a = fs[i], b = fs[j], k = warKey(a, b);
    let d = 0;
    if (wars[a].has(b)) d -= 2;
    if (allied(a, b)) d += 2;
    if (trading(a, b)) d += 1;
    for (const e of wars[a]) if (wars[b].has(e)) { d += 3; break; }
    if (nbs[a].has(b)) d -= 0.5;
    const v = S.rel[k] ?? 0;
    if (!d && !v) continue;
    S.rel[k] = clamp(Math.round((v * 0.97 + d) * 10) / 10, -100, 100);
  }
}
// ИИ: союзы, торговля, предложения игроку
async function aiDiplomacy(f) {
  const me = S.player;
  // союзы между ИИ
  if (Math.random() < 0.12 && alliesOf(f).length < 3) {
    const cands = neighborFactions(f).concat(warsOf(f).flatMap((e) => neighborFactions(e))).filter((g) => g !== f && g !== me && alive(g) && !atWar(f, g) && !allied(f, g) && alliesOf(g).length < 3);
    const g = cands.find((g) => (rel(f, g) >= 25 && warsOf(f).some((e) => atWar(g, e))) || rel(f, g) >= 55);
    if (g) makeAlliance(f, g);
  }
  if (Math.random() < 0.15 && tradersOf(f).length < tradeCap(f)) {
    const pool = neighborFactions(f), far = FACTIONS.map((x) => x.key);
    for (let k = 0; k < 8; k++) pool.push(pick(far));
    const cands = [...new Set(pool)].filter((g) => g !== f && g !== me && alive(g) && !atWar(f, g) && !trading(f, g) && rel(f, g) >= -10 && tradersOf(g).length < tradeCap(g));
    const best = cands.map((g) => [g, deal(f, g)]).filter(([, d]) => d.path).sort((x, y) => y[1].inc - x[1].inc)[0];
    if (best) signTrade(f, best[0]);
  }
  if (S.gold[f] > 1100 && tradersOf(f).length >= tradeCap(f) && tradeCap(f) < 6 && Math.random() < 0.2) {
    const i = provsOf(f).filter((i) => !S.prov[i].mkt).sort((x, y) => P[y].w - P[x].w)[0];
    if (i !== undefined) { S.gold[f] -= marketCost; S.prov[i].mkt = 1; }
  }
  if (!alive(me) || f === me) return;
  const r = rel(f, me);
  // мир с игроком
  if (atWar(f, me) && S.year - S.wars[warKey(f, me)] >= 3 && factionPower(f) < factionPower(me) * 0.8 && Math.random() < 0.12) {
    const tribute = Math.min(Math.round(S.gold[f] * 0.5), 600);
    const ok = await modal(`<h2>🕊 Предложение мира</h2><p>Держава <b>${esc(FK[f].name)}</b> просит мира${tribute > 50 ? ` и готова заплатить <b>${tribute} 💰</b>` : ""}.</p>`, [{ t: "Отказать", v: false }, { t: "Заключить мир", v: true, cls: "primary" }]);
    if (ok) { makePeace(f, me); if (tribute > 50) { S.gold[f] -= tribute; S.gold[me] += tribute; } } else addRel(f, me, -5);
    return;
  }
  if (atWar(f, me)) return;
  // союз с игроком
  if (!allied(f, me) && r >= 45 && alliesOf(f).length < 3 && warsOf(f).some((e) => atWar(me, e)) && Math.random() < 0.08) {
    const common = warsOf(f).filter((e) => atWar(me, e)).map((e) => FK[e].name).join(", ");
    const ok = await modal(`<h2>🤝 Предложение союза</h2><p>Держава <b>${esc(FK[f].name)}</b> предлагает союз против общих врагов: ${esc(common)}.</p><p class=muted>Союзники зовут друг друга на помощь, когда на них нападают, и торгуют между собой.</p>`, [{ t: "Отказать", v: false }, { t: "Заключить союз", v: true, cls: "primary" }]);
    if (ok) makeAlliance(f, me); else addRel(f, me, -8);
    return;
  }
  // торговля с игроком
  if (!trading(f, me) && r >= -10 && tradersOf(f).length < tradeCap(f) && tradersOf(me).length < tradeCap(me) && Math.random() < (r >= 20 || neighborFactions(me).includes(f) ? 0.05 : 0.01)) {
    const d = deal(me, f);
    if (!d.path || d.inc < 35) return;
    const ok = await modal(`<h2>📜 Торговый договор</h2><p>Держава <b>${esc(FK[f].name)}</b> предлагает торговый договор.</p><p>Вы продаёте: ${gList(d.give)}<br>Вы получаете: ${gList(d.get)}<br>Доход: <b>+${d.inc} 💰</b> в год</p><p class=muted>Путь: ${esc(routeText(d.path))}. Занято договоров: ${tradersOf(me).length} из ${tradeCap(me)}.</p>`, [{ t: "Отказать", v: false }, { t: "Подписать", v: true, cls: "primary" }]);
    if (ok) signTrade(f, me); else addRel(f, me, -3);
  }
}

function newGame(player) {
  S = { year: -250, player, gold: {}, prov: P.map((p) => ({ o: p.owner0, lvl: 0, rec: 0, dev: 0, srec: 0, walls: WALLS[p.name] ?? (p.w >= 4 ? 2 : p.w === 3 ? 1 : 0), siege: null })), armies: [], fleets: [], wars: {}, nextId: 1, log: [], won: false };
  for (const f of FACTIONS) {
    const my = provsOf(f.key);
    const wealth = my.reduce((t, i) => t + P[i].w, 0);
    S.gold[f.key] = 500 + wealth * 80;
    if (!my.length) continue;
    const n = clamp(3 + Math.floor(wealth * 0.45), 4, 14);
    S.armies.push({ id: S.nextId++, f: f.key, p: my[0], units: genArmy(f.key, n), moved: false, fleet: null, gen: histGeneral(f.key) });
  }
  const second = { rome: "Панорм", carthage: "Лилибей", seleucid: "Селевкия на Тигре", ptolemy: "Тир", maurya: "Таксила", qin: "Чэнду", macedon: "Коринф", bactria: "Мараканда" };
  for (const [f, name] of Object.entries(second)) {
    const pi = P.findIndex((p) => p.name === name);
    if (pi >= 0) S.armies.push({ id: S.nextId++, f, p: pi, units: genArmy(f, 8), moved: false, fleet: null, gen: newGeneral(f, 2) });
  }
  for (const [f, list] of Object.entries(FLEET_START)) {
    if (!navyOf(f).length) continue;
    for (const [name, n] of list) {
      const pi = P.findIndex((p) => p.name === name);
      if (pi < 0 || !PS[pi].length || S.prov[pi].o !== f) continue;
      S.fleets.push({ id: S.nextId++, f, p: pi, s: -1, ships: genFleet(f, n), mp: FLEET_MP, cargo: null });
    }
  }
  S.wars[warKey("rome", "carthage")] = -264;
  initDiplomacy();
  log(`Вы правите: ${FK[player].name}. ${FK[player].note}`, "good");
  if (warsOf(player).length) log(`Вы уже воюете: ${warsOf(player).map((g) => FK[g].name).join(", ")}`, "war");
  if (alliesOf(player).length) log(`Ваши союзники: ${alliesOf(player).map((g) => FK[g].name).join(", ")}`, "good");
}
function save() { try { localStorage.setItem(SAVE, JSON.stringify(S)); } catch {} }
function load() { try { return JSON.parse(localStorage.getItem(SAVE)); } catch { return null; } }

// ---------------- товары и торговые пути ----------------
const TRADE_MAX = 3600, TOP_GOODS = 4; // предельная «длина» пути; сколько главных товаров идёт по договору
const marketCost = 500;
const goodsAt = (pi) => PROV_GOODS[P[pi].name] || [];
const gIcon = (g) => GOODS[g][1], gName = (g) => GOODS[g][0];
const gList = (gs) => gs.map((g) => `<span title="${esc(gName(g))} — ${esc(GOODS[g][4])}">${gIcon(g)} ${esc(gName(g))}</span>`).join(", ") || "—";
let TC = null; // посчитанная торговля; пересчитывается, когда меняется карта, войны, договоры или флоты в море
function tradeSig() {
  return S.year + "/" + S.prov.map((p) => p.o + (p.siege ? "!" : "")).join() + "/" + Object.keys(S.wars).join() + "/" + Object.keys(S.trade).join() + "/" + S.fleets.filter((x) => x.s >= 0).map((x) => x.f + x.s + ":" + x.ships.length).join();
}
function ownGoods(f) {
  const m = new Map();
  for (const i of provsOf(f)) if (!S.prov[i].siege) for (const g of goodsAt(i)) m.set(g, (m.get(g) || 0) + 1);
  return m;
}
// Можно ли торговому флоту пройти море: враг блокирует, если его корабли сильнее наших
function seaBlocked(z, a, b) {
  let foe = 0, own = 0;
  for (const x of S.fleets) {
    if (x.s !== z || !x.ships.length) continue;
    if (atWar(x.f, a) || atWar(x.f, b)) foe += shipsPower(x.f, x.ships);
    else if (x.f === a || x.f === b) own += shipsPower(x.f, x.ships);
  }
  return foe > own;
}
// Кратчайший путь между столицами: по своим землям и по морю дешевле, через земли врагов хода нет
function tradeRoute(a, b) {
  const from = provsOf(a)[0], to = provsOf(b)[0], n = P.length;
  if (from === undefined || to === undefined || S.prov[from].siege || S.prov[to].siege) return null;
  const dist = new Array(ADJ.length).fill(Infinity), prev = new Array(ADJ.length).fill(-1), done = new Array(ADJ.length).fill(false);
  const ok = (v) => {
    if (v >= n) return !seaBlocked(v - n, a, b);
    if (S.prov[v].siege) return false;
    const o = S.prov[v].o;
    return o === a || o === b || (!atWar(o, a) && !atWar(o, b));
  };
  const home = (v) => v >= n || S.prov[v].o === a || S.prov[v].o === b;
  dist[from] = 0;
  for (;;) {
    let u = -1;
    for (let i = 0; i < dist.length; i++) if (!done[i] && dist[i] < Infinity && (u < 0 || dist[i] < dist[u])) u = i;
    if (u < 0 || dist[u] > TRADE_MAX) return null;
    if (u === to) break;
    done[u] = true;
    for (const [v, km] of ADJ[u]) {
      if (done[v]) continue;
      const d = dist[u] + km * (u < n && v < n && home(u) && home(v) ? 0.4 : 1);
      if (d < dist[v] && ok(v)) { dist[v] = d; prev[v] = u; }
    }
  }
  const path = [];
  for (let v = to; v >= 0; v = prev[v]) path.unshift(v);
  return path;
}
// Выгода договора: продаём то, чего нет у партнёра, и перепродаём привезённое у себя
const marketSize = (f) => Math.min(1.3, 0.45 + provsOf(f).length * 0.08);
function dealOf(a, b, own) {
  const A = own(a), B = own(b);
  const top = (X, Y) => [...X.keys()].filter((g) => !Y.has(g)).sort((x, y) => GOODS[y][2] - GOODS[x][2]);
  const ab = top(A, B), ba = top(B, A);
  const sum = (l) => l.slice(0, TOP_GOODS).reduce((t, g) => t + GOODS[g][2], 0);
  return { a, b, ab, ba, va: Math.round(15 + sum(ab) * 0.6 * marketSize(b) + sum(ba) * 0.15), vb: Math.round(15 + sum(ba) * 0.6 * marketSize(a) + sum(ab) * 0.15) };
}
function trade() {
  if (TC && aiRunning && TC.s === S) return TC; // во время ходов ИИ хватает картины на начало года
  const sig = tradeSig();
  if (TC && TC.s === S && TC.sig === sig) return TC;
  const ownC = {}, own = (f) => (ownC[f] ||= ownGoods(f));
  TC = { s: S, sig, own, routes: {}, imp: {}, inc: {}, toll: {}, prev: {} };
  for (const k of Object.keys(S.trade)) {
    const [a, b] = k.split("|");
    if (!alive(a) || !alive(b)) continue;
    const d = dealOf(a, b, own);
    d.path = tradeRoute(a, b);
    TC.routes[k] = d;
    if (!d.path) continue;
    TC.inc[a] = (TC.inc[a] || 0) + d.va; TC.inc[b] = (TC.inc[b] || 0) + d.vb;
    for (const [to, from, list] of [[b, a, d.ab], [a, b, d.ba]]) { const m = (TC.imp[to] ||= new Map()); for (const g of list) if (!m.has(g)) m.set(g, from); }
    // пошлины тем, через чьи земли идёт караван
    for (const o of new Set(d.path.filter((v) => v < P.length).map((v) => S.prov[v].o))) if (o !== a && o !== b) TC.toll[o] = (TC.toll[o] || 0) + Math.max(4, Math.round((d.va + d.vb) * 0.06));
  }
  return TC;
}
// Выгода возможного договора f с g: { give, get, inc, path }
function deal(f, g) {
  const t = trade(), k = warKey(f, g);
  let d = t.routes[k] || t.prev[k];
  if (!d) { const [a, b] = k.split("|"); d = t.prev[k] = dealOf(a, b, t.own); d.path = tradeRoute(a, b); }
  return d.a === f ? { give: d.ab, get: d.ba, inc: d.va, path: d.path } : { give: d.ba, get: d.ab, inc: d.vb, path: d.path && d.path.slice().reverse() };
}
const hasGood = (f, g) => { const t = trade(); return t.own(f).has(g) || !!(t.imp[f] && t.imp[f].has(g)); };
const luxCount = (f) => Object.keys(GOODS).filter((g) => GOODS[g][3] === "l" && hasGood(f, g)).length;
const luxBonus = (f) => Math.min(0.15, luxCount(f) * 0.015);
const marketsOf = (f) => provsOf(f).filter((i) => S.prov[i].mkt).length;
const tradeCap = (f) => 2 + marketsOf(f);
function routeText(path) {
  if (!path) return "путь перерезан войной или слишком далёк";
  const mid = path.slice(1, -1), step = Math.max(1, Math.ceil(mid.length / 4));
  const names = mid.filter((_, i) => i % step === 0).map((v) => (v < P.length ? P[v].name : "🌊 " + SEA[v - P.length].name));
  return [P[path[0]].name, ...names, P[path[path.length - 1]].name].join(" → ");
}
function signTrade(a, b) { S.trade[warKey(a, b)] = S.year; addRel(a, b, 5); if (involves(a, b)) log(`Торговый договор с державой ${FK[a === S.player ? b : a].name}`, "good"); }
// Цены с учётом товаров
function priceOf(f, ri) {
  const c = rosterOf(f)[ri][1], kind = CLASSES[c].kind;
  let m = 1;
  if (kind === "inf" && hasGood(f, "iron")) m -= 0.1;
  if ((c === "heavy" || c === "spear" || c === "pike") && hasGood(f, "bronze")) m -= 0.1;
  if (kind === "cav" && hasGood(f, "horses")) m -= 0.15;
  if (kind === "ele" && hasGood(f, "eleph")) m -= 0.25;
  return Math.round((costOf(f, ri) * m) / 5) * 5;
}
const shipPrice = (f, ri) => Math.round((shipCost(f, ri) * (hasGood(f, "timber") ? 0.85 : 1)) / 5) * 5;
const wallPrice = (f, st) => Math.round((350 * (st.walls + 1) * (hasGood(f, "timber") ? 0.85 : 1)) / 5) * 5;
const devPrice = (f, st) => Math.round((400 * (st.lvl + 1) * (hasGood(f, "stone") ? 0.85 : 1)) / 5) * 5;
const provIncome = (i) => 40 + P[i].w * 90 + S.prov[i].lvl * 60 + (PS[i].length ? 30 : 0) + (S.prov[i].mkt ? 25 : 0);
const mineIncome = (i) => (goodsAt(i).includes("silver") && !S.prov[i].siege ? 50 : 0);
function budget(f) {
  const t = trade(), my = provsOf(f);
  const tax = my.reduce((s, i) => s + provIncome(i), 0);
  return { tax, lux: Math.round(tax * luxBonus(f)), mines: my.reduce((s, i) => s + mineIncome(i), 0), trade: t.inc[f] || 0, toll: t.toll[f] || 0, up: Math.round(upkeep(f) * (hasGood(f, "salt") ? 0.95 : 1)) };
}
function income(f) { const b = budget(f); return b.tax + b.lux + b.mines + b.trade + b.toll - b.up; }

// ---------------- стены и осады ----------------
const WALL_NAMES = ["нет", "частокол", "каменные стены", "мощные укрепления"];
const EQUIP_NAMES = ["лестницы", "лестницы и таран", "лестницы, таран и осадные башни"];
const wallMult = (w, e) => 1 + w * 0.45 * (1 - 0.3 * e);
const holdYears = (w) => w * 2 + 1;
const besiegers = (pi) => (S.prov[pi].siege ? S.armies.filter((a) => a.siege === pi && a.f === S.prov[pi].siege.f) : []);
function startSiege(a, to) {
  const st = S.prov[to];
  const already = besiegers(to)[0];
  if (a.fleet) { const fl = fleetById(a.fleet); if (fl) fl.cargo = null; a.fleet = null; }
  if (already && already !== a && already.units.length + a.units.length <= MAX_UNITS) {
    already.units.push(...a.units); mergeGen(already, a); S.armies = S.armies.filter((x) => x !== a); already.moved = true; return;
  }
  a.p = to; a.siege = to; a.moved = true;
  if (!st.siege) st.siege = { f: a.f, t: 0 };
  const defPlayer = st.o === S.player;
  log(`Осада: ${P[to].name} осаждён (держава ${FK[a.f].name}; ${WALL_NAMES[st.walls]}; продержится ~${holdYears(st.walls)} г.)`, defPlayer ? "war" : a.f === S.player ? "good" : "");
}
function liftSiege(pi, why) {
  const st = S.prov[pi];
  if (!st.siege) return;
  for (const a of besiegers(pi)) {
    a.siege = null;
    const back = NB[pi].find((j) => S.prov[j].o === a.f);
    if (back !== undefined) a.p = back; else a.units = [];
  }
  if (why && (st.o === S.player || st.siege.f === S.player)) log(why, st.o === S.player ? "good" : "war");
  st.siege = null;
  S.armies = S.armies.filter((x) => x.units.length);
}
function surrender(pi) {
  const st = S.prov[pi], f = st.siege.f, old = st.o;
  for (const d of armiesAt(pi).filter((x) => x.f === old)) d.units = [];
  for (const a of besiegers(pi)) a.siege = null;
  st.o = f; st.siege = null;
  for (const fl of S.fleets.filter((x) => x.p === pi && x.f === old)) { fl.p = -1; fl.s = PS[pi][0]; }
  S.armies = S.armies.filter((x) => x.units.length);
  log(`${P[pi].name} сдался после осады → ${FK[f].name}`, f === S.player ? "good" : old === S.player ? "war" : "");
  checkFall(old);
}
function checkFall(f) {
  if (S.prov.some((p) => p.o === f)) return;
  log(`Держава ${FK[f].name} пала!`, f === S.player ? "war" : "");
  S.armies = S.armies.filter((x) => x.f !== f);
  for (const fl of S.fleets.filter((x) => x.f === f)) destroyFleet(fl);
  for (const o of [S.wars, S.ally, S.trade]) for (const k of Object.keys(o)) if (k.split("|").includes(f)) delete o[k];
}
// Подойти к чужому городу: со стенами — осада или штурм
async function engage(a, to, aiChoice) {
  const st = S.prov[to];
  if (st.siege && st.siege.f === a.f) { startSiege(a, to); return; }
  if (!st.walls) return attack(a, to);
  let choice = aiChoice;
  if (a.f === S.player) {
    const dp = defensePower(to);
    choice = await modal(`<h2>🏰 ${esc(P[to].name)}: город за стенами</h2>
      <p>Укрепления: <b>${WALL_NAMES[st.walls]}</b>. Защитники (сила ${Math.round(dp)}) за стенами сражаются как ${wallMult(st.walls, 0).toFixed(1)}× сильнее, ваша армия — ${Math.round(armyPower(a, true))}.</p>
      <p><b>Осада:</b> армия встаёт у стен, гарнизон голодает. Каждый год осады строится снаряжение (таран, потом башни) — штурм становится легче. Без помощи город сдастся примерно через ${holdYears(st.walls)} г.</p>
      <p><b>Штурм сейчас:</b> только лестницы, большие потери.</p>`,
      [{ t: "Отмена", v: "cancel" }, { t: "⚔ Штурм с лестницами", v: "storm", cls: "danger" }, { t: "🏕 Начать осаду", v: "siege", cls: "primary" }]);
    if (choice === "cancel") return false;
  }
  if (choice === "siege") { startSiege(a, to); renderAll(); return false; }
  return attack(a, to, { equip: 0 });
}
// Полевой бой: вылазка из города или помощь осаждённым
async function fieldBattle(att, def, where) {
  busy = true;
  const playerSide = att.f === S.player ? "a" : def.f === S.player ? "d" : null;
  let res;
  if (playerSide) {
    const list = (us) => us.map((u) => `<tr><td>${icon(u.c)} ${esc(u.n)}</td><td>${u.men}</td></tr>`).join("");
    const choice = await modal(`<h2>Бой у стен: ${esc(P[where].name)}</h2><p>${att.siege === null && def.siege === where ? "Попытка снять осаду" : "Битва в поле"}</p>
      <div style="display:flex;gap:16px"><div style="flex:1"><b style="color:${FK[att.f].color}">■</b> <b>${esc(FK[att.f].name)}</b> (сила ${Math.round(armyPower(att, true))})<div style="margin:3px 0">${genHtml(att.gen)}</div><table class=t>${list(att.units)}</table></div>
      <div style="flex:1"><b style="color:${FK[def.f].color}">■</b> <b>${esc(FK[def.f].name)}</b> (сила ${Math.round(armyPower(def))})<div style="margin:3px 0">${genHtml(def.gen)}</div><table class=t>${list(def.units)}</table></div></div>`,
      [{ t: "Отмена", v: "cancel" }, { t: "Автобой", v: "auto" }, { t: "⚔ Командовать в 3D", v: "3d", cls: "primary" }]);
    if (choice === "cancel") { busy = false; return false; }
    if (choice === "3d") {
      const r = await runBattle({ title: `Бой у стен: ${P[where].name}`, a: packSide(att.f, att.units, att.gen), d: packSide(def.f, def.units, def.gen), player: playerSide });
      res = { won: r.won, a: r.a, d: r.d, shown: true, ga: att.gen ? r.a[att.units.length] : 1, gd: def.gen ? r.d[def.units.length] : 1 };
    }
  }
  if (!res) res = autoResolve(armyPower(att, true), att.units, armyPower(def) * 1.05, def.units, "men");
  att.units.forEach((u, k) => (u.men = res.a[k]));
  def.units.forEach((u, k) => (u.men = res.d[k]));
  const ok = (u) => u.men >= Math.max(5, u.max * 0.08);
  att.units = att.units.filter(ok); def.units = def.units.filter(ok);
  att.moved = true;
  const loser = res.won ? def : att, winner = res.won ? att : def;
  genReport(winner, true, res.won ? res.ga : res.gd, playerSide);
  genReport(loser, false, res.won ? res.gd : res.ga, playerSide);
  if (loser.siege === where) liftSiege(where, `Осада ${P[where].name} снята: держава ${FK[winner.f].name} разбила осаждающих`);
  if (res.won && att.p !== where && att.units.length) {
    const own = armiesAt(where).find((x) => x.f === att.f && x !== att);
    if (own && own.units.length + att.units.length <= MAX_UNITS) { own.units.push(...att.units); mergeGen(own, att); att.units = []; }
    else if (!own) att.p = where;
  }
  S.armies = S.armies.filter((x) => x.units.length);
  if (playerSide && !res.shown) await modal(`<h2>${res.won === (playerSide === "a") ? "Победа!" : "Поражение"}</h2>`, [{ t: "Продолжить", cls: "primary" }]);
  busy = false;
  renderAll();
  return res.won;
}

// ---------------- морские пути ----------------
function seaReach(fl) {
  // все морские зоны, куда флот доплывёт в этот ход: z → путь
  const out = new Map();
  const start = fl.s >= 0 ? [[fl.s, []]] : PS[fl.p].map((z) => [z, [z]]);
  const q = [];
  for (const [z, path] of start) if (path.length <= fl.mp && !out.has(z)) { out.set(z, path); q.push(z); }
  while (q.length) {
    const z = q.shift(), path = out.get(z);
    if (path.length >= fl.mp) continue;
    if (path.length && enemyFleetsIn(z, fl.f).length) continue; // через вражеский флот не проплыть
    for (const n of SEA[z].nb) if (!out.has(n)) { out.set(n, path.concat(n)); q.push(n); }
  }
  return out;
}
const enemyFleetsIn = (z, f) => S.fleets.filter((x) => x.ships.length && atWar(x.f, f) && (x.s === z || (x.p >= 0 && PS[x.p].includes(z))));

// ---------------- карта ----------------
const cv = $("map");
const ctx = cv.getContext("2d");

function draw() {
  if (!S) return;
  const dpr = window.devicePixelRatio || 1;
  const cw = cv.clientWidth, ch = cv.clientHeight;
  if (cv.width !== Math.round(cw * dpr) || cv.height !== Math.round(ch * dpr)) { cv.width = Math.round(cw * dpr); cv.height = Math.round(ch * dpr); }
  const k = view.k;
  ctx.setTransform(1, 0, 0, 1, 0, 0);
  ctx.fillStyle = "#284f66"; ctx.fillRect(0, 0, cv.width, cv.height);
  ctx.setTransform(dpr * k, 0, 0, dpr * k, dpr * view.x, dpr * view.y);
  // море
  const grad = ctx.createLinearGradient(0, 0, 0, H);
  grad.addColorStop(0, "#5d8fa8"); grad.addColorStop(1, "#3f7591");
  ctx.fillStyle = grad; ctx.fillRect(-W, -H, W * 3, H * 3);
  for (const [z, act] of tg.sea) { ctx.fillStyle = act === "battle" ? "rgba(255,110,90,0.35)" : "rgba(255,255,255,0.2)"; ctx.fill(seaCells[z]); }
  if (sel.sea >= 0) { ctx.fillStyle = "rgba(255,255,255,0.15)"; ctx.fill(seaCells[sel.sea]); }
  if (hover.sea >= 0 && hover.sea !== sel.sea) { ctx.fillStyle = "rgba(255,255,255,0.08)"; ctx.fill(seaCells[hover.sea]); }
  ctx.setLineDash([6 / k, 6 / k]); ctx.lineWidth = 1 / k; ctx.strokeStyle = "rgba(220,240,255,0.25)";
  for (const c of seaCells) ctx.stroke(c);
  ctx.setLineDash([]);
  // мелководье
  for (const [w, a] of [[22, 0.12], [12, 0.18], [5, 0.3]]) { ctx.lineWidth = w / k; ctx.strokeStyle = `rgba(200,232,236,${a})`; ctx.stroke(landPath); }
  // суша
  ctx.save();
  ctx.clip(landPath);
  ctx.fillStyle = "#e6dab8"; ctx.fillRect(-200, -200, W + 400, H + 400);
  for (let i = 0; i < P.length; i++) { ctx.fillStyle = PASTEL[S.prov[i].o]; ctx.fill(cells[i]); }
  ctx.fillStyle = fillPattern;
  for (let i = P.length; i < cells.length; i++) ctx.fill(cells[i]);
  if (hover.prov >= 0) { ctx.fillStyle = "rgba(255,255,255,0.18)"; ctx.fill(cells[hover.prov]); }
  for (const [j, act] of tg.prov) { ctx.fillStyle = act === "attack" || act === "land" || act === "siege" || act === "relieve" ? "rgba(220,60,40,0.33)" : "rgba(255,255,255,0.38)"; ctx.fill(cells[j]); }
  if (sel.prov >= 0) { ctx.fillStyle = "rgba(255,255,255,0.25)"; ctx.fill(cells[sel.prov]); }
  // границы
  const inner = new Path2D(), outer = new Path2D(), mine = new Path2D();
  for (const e of EDGES) {
    const oi = e.i < P.length ? S.prov[e.i].o : null, oj = e.j < P.length ? S.prov[e.j].o : null;
    const path = oi === oj ? inner : outer;
    path.moveTo(e.x1, e.y1); path.lineTo(e.x2, e.y2);
    if (oi !== oj && (oi === S.player || oj === S.player)) { mine.moveTo(e.x1, e.y1); mine.lineTo(e.x2, e.y2); }
  }
  ctx.lineCap = "round";
  ctx.lineWidth = 0.8 / k; ctx.strokeStyle = "rgba(90,70,45,0.22)"; ctx.stroke(inner);
  ctx.lineWidth = 1.8 / k; ctx.strokeStyle = "rgba(80,55,35,0.75)"; ctx.stroke(outer);
  ctx.lineWidth = 3 / k; ctx.strokeStyle = "rgba(220,170,40,0.9)"; ctx.stroke(mine);
  if (sel.prov >= 0) { ctx.lineWidth = 2.5 / k; ctx.strokeStyle = "#fff"; ctx.stroke(cells[sel.prov]); }
  ctx.restore();
  ctx.lineWidth = 1 / k; ctx.strokeStyle = "rgba(95,75,50,0.6)"; ctx.stroke(landPath);

  ctx.textAlign = "center"; ctx.textBaseline = "middle";
  // названия морей
  if (k >= 0.28) {
    ctx.font = `italic ${13 / k}px Georgia`;
    ctx.fillStyle = "rgba(235,248,255,0.65)";
    for (const s of SEA) ctx.fillText(s.name, s.x, s.y + 22 / k);
  }
  // названия держав
  const fa = clamp((1.5 - k) / 0.6, 0, 1);
  if (fa > 0) {
    const groups = {};
    for (let i = 0; i < P.length; i++) { const o = S.prov[i].o; (groups[o] ||= []).push(P[i]); }
    for (const [o, ps] of Object.entries(groups)) {
      const x = ps.reduce((t, p) => t + p.x, 0) / ps.length, y = ps.reduce((t, p) => t + p.y, 0) / ps.length;
      const size = 10 + Math.sqrt(ps.length) * 10;
      if (size * k < 13) continue;
      ctx.font = `bold ${size}px Georgia`;
      ctx.letterSpacing = `${size * 0.08}px`;
      ctx.globalAlpha = fa * 0.8;
      ctx.lineWidth = size * 0.14; ctx.strokeStyle = "rgba(245,238,215,0.85)";
      const name = FK[o].name.replace(/ \(.*\)/, "").toUpperCase();
      ctx.strokeText(name, x, y);
      ctx.fillStyle = mix(FK[o].color, "#2a1d10", 0.45); ctx.fillText(name, x, y);
    }
    ctx.letterSpacing = "0px"; ctx.globalAlpha = 1;
  }
  // города
  ctx.textBaseline = "top";
  for (const p of P) {
    const r = (2 + p.w * 0.45) / k, wl = S.prov[p.i].walls;
    if (S.prov[p.i].siege) {
      ctx.save(); ctx.setLineDash([4 / k, 3 / k]); ctx.lineWidth = 2.5 / k; ctx.strokeStyle = FK[S.prov[p.i].siege.f].color;
      ctx.beginPath(); ctx.arc(p.x, p.y, r + 9 / k, 0, 7); ctx.stroke(); ctx.restore();
    }
    if (wl) {
      const q = r + (1.5 + wl) / k;
      ctx.beginPath();
      for (let t = 0; t < 8; t++) { const a1 = (t / 8) * Math.PI * 2, a2 = ((t + 0.5) / 8) * Math.PI * 2; ctx.lineTo(p.x + Math.cos(a1) * q * 1.15, p.y + Math.sin(a1) * q * 1.15); ctx.lineTo(p.x + Math.cos(a2) * q * 0.85, p.y + Math.sin(a2) * q * 0.85); }
      ctx.closePath(); ctx.fillStyle = wl === 1 ? "#8a6a42" : "#8c8476"; ctx.fill();
      ctx.lineWidth = 1 / k; ctx.strokeStyle = "#fff8e6"; ctx.stroke();
    }
    ctx.beginPath(); ctx.arc(p.x, p.y, r, 0, 7);
    ctx.fillStyle = "#3a2a1a"; ctx.fill();
    ctx.lineWidth = 1.2 / k; ctx.strokeStyle = "#fff8e6"; ctx.stroke();
    if (k >= 0.8 || (p.w >= 4 && k >= 0.45) || p.i === sel.prov) {
      ctx.font = `${(p.w >= 4 ? 13 : 11.5) / k}px Georgia`;
      ctx.lineWidth = 3 / k; ctx.strokeStyle = "rgba(250,244,225,0.9)";
      ctx.strokeText(p.name, p.x, p.y + r + 2 / k);
      ctx.fillStyle = "#2b1d10"; ctx.fillText(p.name, p.x, p.y + r + 2 / k);
    }
  }
  ctx.textBaseline = "middle";
  if (showPaths) drawTrade();
  // флоты и армии
  for (const fl of S.fleets) drawFleet(fl);
  for (const a of S.armies) if (a.p >= 0) drawArmy(a);
  if (tut && TUT[tut.i].ring && !sel.army && myArmy()) {
    const [x, y] = armyPos(myArmy()), big = Math.floor(Date.now() / 350) % 2;
    ctx.beginPath(); ctx.arc(x, y, (big ? 24 : 18) / k, 0, 7); ctx.lineWidth = 7 / k; ctx.strokeStyle = "rgba(40,20,0,0.6)"; ctx.stroke();
    ctx.lineWidth = 4 / k; ctx.strokeStyle = "#ffe14d"; ctx.stroke();
  }
}
// Товары у городов и торговые пути
function drawTrade() {
  const k = view.k, t = trade();
  const node = (v) => (v < P.length ? P[v] : SEA[v - P.length]);
  const routes = Object.entries(t.routes).filter(([, d]) => d.path).sort(([a], [b]) => a.split("|").includes(S.player) - b.split("|").includes(S.player));
  ctx.lineJoin = "round"; ctx.lineCap = "round";
  for (const [key, d] of routes) {
    const mine = key.split("|").includes(S.player), pts = d.path.map(node);
    const path = new Path2D(); path.moveTo(pts[0].x, pts[0].y);
    for (let i = 1; i < pts.length - 1; i++) path.quadraticCurveTo(pts[i].x, pts[i].y, (pts[i].x + pts[i + 1].x) / 2, (pts[i].y + pts[i + 1].y) / 2);
    path.lineTo(pts[pts.length - 1].x, pts[pts.length - 1].y);
    ctx.lineWidth = (mine ? 6 : 3) / k; ctx.strokeStyle = mine ? "rgba(60,35,10,0.75)" : "rgba(255,250,230,0.5)"; ctx.stroke(path);
    ctx.setLineDash([9 / k, 6 / k]); ctx.lineWidth = (mine ? 3 : 1.4) / k; ctx.strokeStyle = mine ? "#ffd75e" : "rgba(110,60,20,0.8)"; ctx.stroke(path); ctx.setLineDash([]);
  }
  if (k < 0.35) return;
  for (const p of P) {
    const gs = goodsAt(p.i);
    if (!gs.length || (k < 0.7 && p.w < 2 && S.prov[p.i].o !== S.player)) continue;
    ctx.save(); ctx.translate(p.x, p.y); ctx.scale(1 / k, 1 / k);
    const w = gs.length * 17 + 4;
    ctx.translate(-w / 2 - 1, 0); // слева от города: справа стоят армии
    ctx.fillStyle = "rgba(250,244,225,0.88)"; ctx.strokeStyle = "rgba(90,65,35,0.7)"; ctx.lineWidth = 1;
    ctx.fillRect(-w / 2, -27, w, 18); ctx.strokeRect(-w / 2, -27, w, 18);
    ctx.font = "13px 'Segoe UI Emoji', 'Apple Color Emoji', 'Noto Color Emoji', sans-serif"; ctx.fillStyle = "#000";
    gs.forEach((g, i) => ctx.fillText(gIcon(g), -w / 2 + 10.5 + i * 17, -17));
    ctx.restore();
  }
}
function drawArmy(a) {
  const k = view.k, [x, y] = armyPos(a), r = 11 / k;
  ctx.beginPath(); ctx.arc(x + 1.5 / k, y + 2 / k, r, 0, 7); ctx.fillStyle = "rgba(0,0,0,0.25)"; ctx.fill();
  ctx.beginPath(); ctx.arc(x, y, r, 0, 7);
  ctx.fillStyle = FK[a.f].color; ctx.fill();
  ctx.lineWidth = (a === sel.army ? 3.5 : 2) / k;
  ctx.strokeStyle = a === sel.army ? "#fff" : a.f === S.player ? "#ffd75e" : "rgba(30,20,10,0.8)";
  ctx.stroke();
  ctx.font = `bold ${11 / k}px Georgia`; ctx.fillStyle = "#fff"; ctx.fillText(a.units.length, x, y + 0.5 / k);
  if (a.f === S.player && !a.moved) { ctx.beginPath(); ctx.arc(x + r * 0.8, y - r * 0.8, 3.5 / k, 0, 7); ctx.fillStyle = "#7CFC00"; ctx.fill(); }
}
function drawFleet(fl) {
  const k = view.k, [x, y] = fleetPos(fl), s = 1 / k;
  ctx.save(); ctx.translate(x, y); ctx.scale(s, s);
  // корпус
  ctx.beginPath(); ctx.moveTo(-15, 2); ctx.lineTo(15, 2); ctx.lineTo(10, 8); ctx.lineTo(-11, 8); ctx.closePath();
  ctx.fillStyle = "#5b3a1e"; ctx.fill();
  ctx.lineWidth = fl === sel.fleet ? 3 : 1.5; ctx.strokeStyle = fl === sel.fleet ? "#fff" : fl.f === S.player ? "#ffd75e" : "#1d120a"; ctx.stroke();
  // парус
  ctx.beginPath(); ctx.moveTo(0, -14); ctx.lineTo(0, 2); ctx.moveTo(-9, -11); ctx.quadraticCurveTo(-2, -3, -9, 0); ctx.lineTo(9, 0); ctx.quadraticCurveTo(2, -3, 9, -11); ctx.closePath();
  ctx.fillStyle = FK[fl.f].color; ctx.fill();
  ctx.lineWidth = 1.2; ctx.strokeStyle = "#1d120a"; ctx.stroke();
  ctx.font = "bold 10px Georgia"; ctx.fillStyle = "#fff"; ctx.fillText(fl.ships.length, 0, -5);
  if (fl.cargo) { ctx.beginPath(); ctx.arc(14, -10, 5, 0, 7); ctx.fillStyle = FK[fl.f].color; ctx.fill(); ctx.strokeStyle = "#fff"; ctx.lineWidth = 1.5; ctx.stroke(); }
  if (fl.f === S.player && fl.mp > 0) { ctx.beginPath(); ctx.arc(-15, -6, 3.5, 0, 7); ctx.fillStyle = "#7CFC00"; ctx.fill(); }
  ctx.restore();
}
function armyPos(a) {
  const here = armiesAt(a.p), idx = here.indexOf(a), p = P[a.p];
  return [p.x + (14 + idx * 22) / view.k, p.y - 12 / view.k];
}
function fleetPos(fl) {
  if (fl.s >= 0) {
    const here = S.fleets.filter((x) => x.s === fl.s), idx = here.indexOf(fl);
    return [SEA[fl.s].x + ((idx % 4) * 34 - 30) / view.k, SEA[fl.s].y + (Math.floor(idx / 4) * 26 - 4) / view.k];
  }
  const here = S.fleets.filter((x) => x.p === fl.p), idx = here.indexOf(fl);
  const [px, py] = PORT[fl.p];
  return [px + idx * 30 / view.k, py];
}
const toBase = (sx, sy) => [(sx - view.x) / view.k, (sy - view.y) / view.k];

// панорама, масштаб, подсказка
let drag = null;
cv.addEventListener("mousedown", (e) => { if (e.button === 0) drag = { x: e.clientX, y: e.clientY, vx: view.x, vy: view.y, moved: false }; });
window.addEventListener("mousemove", (e) => {
  if (drag) {
    const dx = e.clientX - drag.x, dy = e.clientY - drag.y;
    if (Math.abs(dx) + Math.abs(dy) > 4) { drag.moved = true; cv.classList.add("drag"); }
    if (drag.moved) { view.x = drag.vx + dx; view.y = drag.vy + dy; requestAnimationFrame(draw); return; }
  }
  if (e.target === cv && S) onHover(e); else $("tip").style.display = "none";
});
window.addEventListener("mouseup", (e) => {
  if (!drag) return;
  const wasMoved = drag.moved;
  drag = null; cv.classList.remove("drag");
  if (!wasMoved && e.target === cv) onClick(e);
});
cv.addEventListener("wheel", (e) => {
  e.preventDefault();
  const r = cv.getBoundingClientRect();
  const mx = e.clientX - r.left, my = e.clientY - r.top;
  const [bx, by] = toBase(mx, my);
  const minK = Math.min(cv.clientWidth / W, cv.clientHeight / H) * 0.9;
  view.k = clamp(view.k * (e.deltaY < 0 ? 1.15 : 1 / 1.15), minK, 3);
  view.x = mx - bx * view.k; view.y = my - by * view.k;
  draw();
}, { passive: false });
cv.addEventListener("contextmenu", (e) => { e.preventDefault(); clearSel(); renderSide(); draw(); });
window.addEventListener("resize", draw);

function locate(bx, by) {
  if (hitCtx.isPointInPath(landPath, bx, by)) { const i = P.find(bx, by); return i < P.length ? { prov: i, sea: -1 } : { prov: -1, sea: -1 }; }
  return { prov: -1, sea: seaDel.find(bx, by) };
}
function onHover(e) {
  const r = cv.getBoundingClientRect();
  const [bx, by] = toBase(e.clientX - r.left, e.clientY - r.top);
  const h = locate(bx, by);
  const tip = $("tip");
  if (h.prov !== hover.prov || h.sea !== hover.sea) { hover = h; requestAnimationFrame(draw); }
  let html = "";
  if (h.prov >= 0) {
    const o = S.prov[h.prov].o;
    const act = tg.prov.get(h.prov);
    const stp = S.prov[h.prov];
    html = `<b>${esc(P[h.prov].name)}</b><br><span style="color:${FK[o].color}">■</span> ${esc(FK[o].name)}${o !== S.player ? (atWar(S.player, o) ? ' · <span style="color:#ff9b8a">война</span>' : allied(S.player, o) ? ' · <span style="color:#7be07b">союз</span>' : ` · <span style="color:${relColor(rel(S.player, o))}">${relName(rel(S.player, o))}</span>`) : ""}<br>${"★".repeat(P[h.prov].w)}${stp.walls ? " · 🏰 " + WALL_NAMES[stp.walls] : ""}${PS[h.prov].length ? " · ⚓ гавань" : ""}${goodsAt(h.prov).length ? "<br>" + goodsAt(h.prov).map((g) => gIcon(g) + " " + gName(g)).join(", ") : ""}${stp.siege ? `<br><span style="color:#b03020">Осада: ${esc(FK[stp.siege.f].name)}, год ${stp.siege.t}</span>` : ""}`;
    if (act) html += `<br><i>${{ move: "идти сюда", attack: "атаковать", siege: "осада или штурм", relieve: "снять осаду", merge: "соединить армии", dock: "войти в гавань", land: "высадить десант", unload: "высадить армию" }[act]}</i>`;
  } else if (h.sea >= 0) {
    const fl = S.fleets.filter((x) => x.s === h.sea);
    html = `<b>${esc(SEA[h.sea].name)}</b>${fl.length ? "<br>" + fl.map((x) => `<span style="color:${FK[x.f].color}">■</span> ${esc(FK[x.f].name)}: ${x.ships.length} кор.`).join("<br>") : ""}`;
    const act = tg.sea.get(h.sea);
    if (act) html += `<br><i>${act === "battle" ? "морской бой!" : "плыть сюда"}</i>`;
  }
  if (!html) { tip.style.display = "none"; return; }
  tip.innerHTML = html; tip.style.display = "block";
  tip.style.left = e.clientX + 16 + "px"; tip.style.top = e.clientY + 14 + "px";
}

function clearSel() { sel = { prov: -1, army: null, fleet: null, sea: -1 }; tg = { prov: new Map(), sea: new Map() }; hint(""); }
async function onClick(e) {
  if (busy || aiRunning || !S) return;
  const r = cv.getBoundingClientRect();
  const [bx, by] = toBase(e.clientX - r.left, e.clientY - r.top);
  const tokHit = (x, y) => Math.hypot(bx - x, by - y) < 14 / view.k;
  const h = locate(bx, by);
  const targetHit = (h.prov >= 0 && tg.prov.has(h.prov)) || (h.sea >= 0 && tg.sea.has(h.sea));
  if (!targetHit) {
    for (const fl of S.fleets) { const [x, y] = fleetPos(fl); if (tokHit(x, y)) { selectFleet(fl); return; } }
    for (const a of S.armies) { if (a.p < 0) continue; const [x, y] = armyPos(a); if (tokHit(x, y)) { selectArmy(a); return; } }
  }
  if (sel.army && h.prov >= 0 && tg.prov.has(h.prov)) { await orderMove(sel.army, h.prov); return; }
  if (sel.fleet) {
    if (h.sea >= 0 && tg.sea.has(h.sea)) { await orderSail(sel.fleet, h.sea); return; }
    if (h.prov >= 0 && tg.prov.has(h.prov)) { await orderFleetProv(sel.fleet, h.prov, tg.prov.get(h.prov)); return; }
  }
  clearSel();
  if (h.prov >= 0) sel.prov = h.prov; else if (h.sea >= 0) sel.sea = h.sea;
  renderSide(); draw();
}
function selectArmy(a) {
  clearSel();
  sel.army = a; sel.prov = a.p;
  if (a.f === S.player && !a.moved) for (const j of NB[a.p]) {
    const o = S.prov[j].o;
    tg.prov.set(j, o === S.player ? (besiegers(j).some((b) => b.f !== S.player) ? "relieve" : armiesAt(j).some((x) => x.f === S.player) ? "merge" : "move") : S.prov[j].siege && S.prov[j].siege.f === S.player ? "merge" : S.prov[j].walls ? "siege" : "attack");
  }
  renderSide(); draw();
  hint(a.f === S.player ? (a.moved ? "Эта армия уже ходила в этом году" : "Щёлкните подсвеченную провинцию: белая — перейти, красная — напасть. За море — на флоте") : "");
}
function selectFleet(fl) {
  clearSel();
  sel.fleet = fl;
  if (fl.s >= 0) sel.sea = fl.s; else sel.prov = fl.p;
  if (fl.f === S.player) {
    const reach = seaReach(fl);
    for (const [z, path] of reach) if (path.length) tg.sea.set(z, enemyFleetsIn(z, fl.f).length ? "battle" : "sail");
    if (fl.mp > 0) for (const [z, path] of reach) {
      if (path.length + 1 > fl.mp && !(fl.s === z)) continue;
      if (path.length + 1 > fl.mp) continue;
      for (const j of SEA[z].coast) if (S.prov[j].o === S.player && j !== fl.p) tg.prov.set(j, "dock");
    }
    const army = fl.cargo && armyById(fl.cargo);
    if (fl.s >= 0 && army && !army.moved) for (const j of SEA[fl.s].coast) tg.prov.set(j, S.prov[j].o === S.player ? "unload" : "land");
  }
  renderSide(); draw();
  hint(fl.f === S.player ? (fl.mp > 0 ? `Флот: ${fl.mp} хода по морю. Щёлкните море — плыть, свою гавань — причалить${fl.cargo ? ", берег — высадить десант (из текущего моря)" : ""}` : "Флот в этом году больше не может плыть" + (fl.cargo && fl.s >= 0 ? " — но может высадить десант на соседний берег" : "")) : "");
}
function hint(t) { const h = $("hint"); h.textContent = t; h.style.display = t ? "block" : "none"; }

async function orderMove(a, to) {
  const owner = S.prov[to].o;
  const enemyBes = besiegers(to).find((b) => b.f !== S.player);
  if (owner === S.player && enemyBes) { await fieldBattle(a, enemyBes, to); clearSel(); sel.prov = to; renderAll(); save(); return; }
  if (owner === S.player) {
    const other = armiesAt(to).find((x) => x.f === S.player && x.siege == null);
    if (other) {
      if (other.units.length + a.units.length > MAX_UNITS) { await modal(`<h2>Слишком много отрядов</h2><p>В одной армии не больше ${MAX_UNITS} отрядов.</p>`, [{ t: "Понятно" }]); return; }
      other.units.push(...a.units); mergeGen(other, a); other.moved = true;
      S.armies = S.armies.filter((x) => x !== a);
      selectArmy(other);
    } else { a.p = to; a.moved = true; selectArmy(a); }
    save(); renderTop(); return;
  }
  if (!(S.prov[to].siege && S.prov[to].siege.f === S.player) && !(await askWar(owner, P[to].name))) return;
  await engage(a, to);
  clearSel(); sel.prov = to;
  renderAll(); save();
}
async function askWar(owner, where) {
  if (atWar(S.player, owner)) return true;
  const al = alliesOf(owner).filter((c) => c !== S.player && !atWar(c, S.player) && !allied(c, S.player));
  const ok = await modal(`<h2>Объявить войну?</h2><p>${esc(where)} принадлежит державе <b>${esc(FK[owner].name)}</b>. ${allied(S.player, owner) ? "<b style='color:#ff9b8a'>Это ваш союзник!</b> Нападение — вероломство: все державы станут доверять вам меньше." : trading(S.player, owner) ? "Вы с ней торгуете — договор будет разорван." : "Вы в мире с ней."}</p>
    ${al.length ? `<p>Её союзники могут вступить в войну: <b>${al.map((c) => esc(FK[c].name)).join(", ")}</b>.</p>` : ""}<p class="muted">${esc(FK[owner].note)}</p>`,
    [{ t: "Отмена", v: false }, { t: "Объявить войну", v: true, cls: "danger" }]);
  if (ok) await declareWar(S.player, owner);
  return ok;
}
async function orderSail(fl, z) {
  const path = seaReach(fl).get(z);
  if (!path) return;
  busy = true;
  await sail(fl, path);
  busy = false;
  if (S.fleets.includes(fl)) selectFleet(fl); else clearSel();
  save(); renderAll();
}
async function orderFleetProv(fl, j, act) {
  if (act === "dock") {
    const reach = seaReach(fl);
    let best = null;
    for (const z of PS[j]) { const p = reach.get(z); if (p && (!best || p.length < best.length)) best = p; }
    if (!best) return;
    busy = true;
    const ok = await sail(fl, best);
    busy = false;
    if (ok && S.fleets.includes(fl) && fl.mp > 0) dock(fl, j);
  } else if (act === "unload" || act === "land") {
    const army = armyById(fl.cargo);
    if (act === "land" && !(await askWar(S.prov[j].o, P[j].name))) return;
    busy = true;
    await land(fl, army, j);
    busy = false;
  }
  if (S.fleets.includes(fl)) selectFleet(fl); else clearSel();
  save(); renderAll();
}
function dock(fl, j) {
  fl.s = -1; fl.p = j; fl.mp = Math.max(0, fl.mp - 1);
  const other = S.fleets.find((x) => x !== fl && x.f === fl.f && x.p === j);
  if (other && other.ships.length + fl.ships.length <= MAX_SHIPS && !(other.cargo && fl.cargo)) {
    other.ships.push(...fl.ships); other.cargo = other.cargo || fl.cargo; other.mp = Math.min(other.mp, fl.mp);
    S.fleets = S.fleets.filter((x) => x !== fl);
    if (sel.fleet === fl) sel.fleet = other;
  }
}
async function sail(fl, path) {
  for (const z of path) {
    const from = fl.s;
    fl.p = -1; fl.s = z; fl.mp = Math.max(0, fl.mp - 1);
    const foes = enemyFleetsIn(z, fl.f);
    if (foes.length) {
      const won = await seaBattle(fl, z, foes, from);
      if (!won || !S.fleets.includes(fl)) return false;
    }
  }
  return true;
}
async function land(fl, army, j) {
  if (!army) return;
  if (S.prov[j].o === army.f) {
    const other = armiesAt(j).find((x) => x.f === army.f);
    if (other && other.units.length + army.units.length <= MAX_UNITS) { other.units.push(...army.units); mergeGen(other, army); S.armies = S.armies.filter((x) => x !== army); }
    else if (other) return;
    else { army.p = j; army.moved = true; }
    army.fleet = null; fl.cargo = null;
    return;
  }
  await engage(army, j);
}
function embark(a, fl) {
  a.p = -1; a.fleet = fl.id; fl.cargo = a.id;
}
function unloadDocked(fl) {
  const army = armyById(fl.cargo);
  if (!army) { fl.cargo = null; return; }
  const other = armiesAt(fl.p).find((x) => x.f === army.f);
  if (other) { if (other.units.length + army.units.length > MAX_UNITS) return false; other.units.push(...army.units); mergeGen(other, army); S.armies = S.armies.filter((x) => x !== army); }
  else army.p = fl.p;
  army.fleet = null; fl.cargo = null;
  return true;
}
function destroyFleet(fl, why) {
  if (fl.cargo) { const a = armyById(fl.cargo); if (a) { S.armies = S.armies.filter((x) => x !== a); if (fl.f === S.player) log(`Армия на борту погибла вместе с флотом`, "war"); } }
  S.fleets = S.fleets.filter((x) => x !== fl);
  if (why) log(why, fl.f === S.player ? "war" : "");
}

// ---------------- сражения ----------------
async function attack(a, to, opts = {}) {
  busy = true;
  const attF = a.f, defF = S.prov[to].o;
  const defArmies = armiesAt(to).filter((x) => x.f === defF);
  const dGen = bestGen(defArmies), aGen = a.gen;
  const walls = S.prov[to].walls || 0, equip = Math.min(2, (opts.equip ?? 0) + (walls && has(aGen, "engineer") ? 1 : 0)), wm = wallMult(walls, equip) * (walls && has(dGen, "engineer") ? 1.15 : 1);
  const defUnits = defArmies.flatMap((x) => x.units).concat(garrison(to));
  const attUnits = a.units;
  const fromSea = a.p < 0;
  let res;
  const playerSide = attF === S.player ? "a" : defF === S.player ? "d" : null;
  if (playerSide) {
    const pa = armyPower(a, true) * (fromSea ? 0.9 : 1), pd = unitsPower(defF, defUnits) * genMult(dGen) * 1.15 * wm;
    const list = (f, us) => us.map((u) => `<tr><td>${icon(u.c)} ${esc(u.n)}${u.garrison ? " <span class=muted>(гарнизон)</span>" : ""}</td><td>${u.men}</td></tr>`).join("");
    const html = `<h2>${walls ? "🏰 Штурм" : "Битва за"} ${esc(P[to].name)}${fromSea ? " — десант" : ""}</h2>
      ${walls ? `<p>Стены: <b>${WALL_NAMES[walls]}</b>. Снаряжение: <b>${EQUIP_NAMES[equip]}</b>.</p>` : ""}
      <p>${playerSide === "a" ? "Вы нападаете" : `<b style="color:#ff9b8a">На вас напала держава ${esc(FK[attF].name)}!</b>`}</p>
      <div style="display:flex;gap:16px">
        <div style="flex:1"><b style="color:${FK[attF].color}">■</b> <b>${esc(FK[attF].name)}</b> (сила ${Math.round(pa)})<div style="margin:3px 0">${genHtml(aGen)}</div><table class=t>${list(attF, attUnits)}</table></div>
        <div style="flex:1"><b style="color:${FK[defF].color}">■</b> <b>${esc(FK[defF].name)}</b> (сила ${Math.round(pd)}${walls ? ", со стенами" : ", с защитой города"})<div style="margin:3px 0">${genHtml(dGen)}</div><table class=t>${list(defF, defUnits)}</table></div>
      </div>`;
    const btns = [{ t: "Автобой", v: "auto" }, { t: "⚔ Командовать в 3D", v: "3d", cls: "primary" }];
    if (playerSide === "a") btns.unshift({ t: "Отмена", v: "cancel" });
    const choice = await modal(html, btns);
    if (choice === "cancel") { busy = false; return false; }
    if (choice === "3d") {
      const r = await runBattle({ title: `${walls ? "Штурм" : "Битва за"} ${P[to].name}`, a: packSide(attF, attUnits, aGen), d: packSide(defF, defUnits, dGen), player: playerSide, siege: walls ? { walls, equip } : null });
      res = { won: r.won, a: r.a, d: r.d, shown: true, ga: aGen ? r.a[attUnits.length] : undefined, gd: dGen ? r.d[defUnits.length] : undefined };
    }
  }
  if (!res) res = autoResolve(armyPower(a, true) * (fromSea ? 0.9 : 1), attUnits, unitsPower(defF, defUnits) * genMult(dGen) * 1.15 * wm, defUnits, "men");
  attUnits.forEach((u, k) => (u.men = res.a[k]));
  defUnits.forEach((u, k) => (u.men = res.d[k]));
  const ok = (u) => u.men >= Math.max(5, u.max * 0.08);
  a.units = a.units.filter(ok);
  for (const d of defArmies) d.units = d.units.filter(ok);
  a.moved = true;
  const lostA = attUnits.length - a.units.length;
  genReport(a, res.won, res.ga, playerSide);
  const dArmy = defArmies.find((x) => x.gen === dGen);
  if (dArmy) genReport(dArmy, !res.won, res.gd, playerSide);
  if (res.won) {
    for (const b of besiegers(to)) if (b !== a) b.siege = null;
    S.prov[to].o = attF; S.prov[to].lvl = Math.max(0, S.prov[to].lvl - 1); S.prov[to].siege = null; a.siege = null;
    if (walls) S.prov[to].walls = walls - 1;
    for (const d of defArmies) {
      const back = NB[to].find((j) => S.prov[j].o === defF && !armiesAt(j).some((x) => x.f === defF && x !== d));
      if (back !== undefined && d.units.length) d.p = back; else d.units = [];
    }
    for (const fl of S.fleets.filter((x) => x.p === to && x.f === defF)) { fl.p = -1; fl.s = PS[to][0]; }
    if (a.units.length) {
      a.p = to;
      if (a.fleet) { const fl = fleetById(a.fleet); if (fl) fl.cargo = null; a.fleet = null; }
    }
    log(`${P[to].name} → ${FK[attF].name} (${walls ? "взят штурмом у" : "отнято у"}: ${FK[defF].name})`, playerSide === "a" ? "good" : playerSide === "d" ? "war" : "");
    checkFall(defF);
  } else if (playerSide) log(`${P[to].name}: штурм отбит (нападала держава ${FK[attF].name})`, playerSide === "d" ? "good" : "war");
  if (!a.units.length && a.fleet) { const fl = fleetById(a.fleet); if (fl) fl.cargo = null; }
  S.armies = S.armies.filter((x) => x.units.length);
  if (playerSide && !res.shown) {
    const txt = res.won === (playerSide === "a") ? "Победа!" : "Поражение";
    await modal(`<h2>${txt}</h2><p>${res.won ? `${esc(P[to].name)} теперь принадлежит державе ${esc(FK[attF].name)}.` : `${esc(P[to].name)} выстоял.`}</p><p class=muted>Нападавшие потеряли ${lostA} отрядов.</p>`, [{ t: "Продолжить", cls: "primary" }]);
  }
  busy = false;
  renderAll();
  return res.won;
}
function autoResolve(powA, us1, powD, us2, field) {
  const pa = powA * rnd(0.8, 1.2), pd = powD * rnd(0.8, 1.2);
  const won = pa > pd;
  const ratio = Math.min(pa, pd) / Math.max(pa, pd, 1);
  const loserLoss = rnd(0.45, 0.8), winnerLoss = clamp(0.45 * ratio * ratio + 0.04, 0.03, 0.6);
  const hit = (us, loss) => us.map((u) => Math.max(0, Math.round(u[field] * (1 - clamp(loss * rnd(0.7, 1.3), 0, 1)))));
  return { won, a: hit(us1, won ? winnerLoss : loserLoss), d: hit(us2, won ? loserLoss : winnerLoss) };
}
async function seaBattle(att, z, foes, from) {
  // защищается сильнейшая вражеская держава в этом море
  const byF = {};
  for (const x of foes) (byF[x.f] ||= []).push(x);
  const defF = Object.keys(byF).sort((a, b) => byF[b].reduce((t, x) => t + shipsPower(b, x.ships), 0) - byF[a].reduce((t, x) => t + shipsPower(a, x.ships), 0))[0];
  const defFleets = byF[defF];
  const attF = att.f;
  const attShips = att.ships, defShips = defFleets.flatMap((x) => x.ships);
  const playerSide = attF === S.player ? "a" : defF === S.player ? "d" : null;
  let res;
  if (playerSide) {
    const list = (f, ss) => ss.map((s) => `<tr><td>⛵ ${esc(s.n)}</td><td><span class="bar"><i style="width:${(100 * s.hp) / s.max}%"></i></span></td></tr>`).join("");
    const html = `<h2>Морской бой: ${esc(SEA[z].name)}</h2>
      <p>${playerSide === "a" ? "Ваш флот атакует" : `<b style="color:#ff9b8a">На ваш флот напала держава ${esc(FK[attF].name)}!</b>`}</p>
      <div style="display:flex;gap:16px">
        <div style="flex:1"><b style="color:${FK[attF].color}">■</b> <b>${esc(FK[attF].name)}</b> (сила ${Math.round(shipsPower(attF, attShips))})<table class=t>${list(attF, attShips)}</table></div>
        <div style="flex:1"><b style="color:${FK[defF].color}">■</b> <b>${esc(FK[defF].name)}</b> (сила ${Math.round(shipsPower(defF, defShips))})<table class=t>${list(defF, defShips)}</table></div>
      </div>${att.cargo ? `<p class=muted>На борту армия — если флот погибнет, погибнет и она.</p>` : ""}`;
    const choice = await modal(html, [{ t: "Автобой", v: "auto" }, { t: "⚓ Командовать в 3D", v: "3d", cls: "primary" }]);
    if (choice === "3d") {
      const pack = (f, ss) => ({ name: FK[f].name, color: FK[f].color, ships: ss.map((s) => ({ name: s.n, hp: s.hp, ...shipStats(f, s) })) });
      const r = await runNaval({ title: `Морской бой: ${SEA[z].name}`, a: pack(attF, attShips), d: pack(defF, defShips), player: playerSide });
      res = { won: r.won, a: r.a, d: r.d, shown: true };
    }
  }
  if (!res) res = autoResolve(shipsPower(attF, attShips), attShips, shipsPower(defF, defShips), defShips, "hp");
  attShips.forEach((s, k) => (s.hp = res.a[k]));
  defShips.forEach((s, k) => (s.hp = res.d[k]));
  const afloat = (s) => s.hp >= s.max * (res.shown ? 0.1 : 0.35);
  const lostA = attShips.filter((s) => !afloat(s)).length, lostD = defShips.filter((s) => !afloat(s)).length;
  att.ships = att.ships.filter(afloat);
  for (const d of defFleets) d.ships = d.ships.filter(afloat);
  const loserFleets = res.won ? defFleets : [att];
  for (const fl of loserFleets) {
    if (!fl.ships.length) { destroyFleet(fl); continue; }
    if (fl.p >= 0) { fl.mp = 0; continue; } // укрылся в гавани
    const back = fl === att && from >= 0 ? from : SEA[fl.s].nb.find((n) => !enemyFleetsIn(n, fl.f).length);
    if (back !== undefined && back >= 0) { fl.s = back; fl.mp = 0; }
    else if (fl === att && from < 0) { /* отступил обратно в гавань */ const port = PS.findIndex((zs, i) => zs.includes(z) && S.prov[i].o === fl.f); if (port >= 0) { fl.s = -1; fl.p = port; fl.mp = 0; } else destroyFleet(fl); }
    else destroyFleet(fl);
  }
  for (const d of defFleets) if (!d.ships.length && S.fleets.includes(d)) destroyFleet(d);
  if (!att.ships.length && S.fleets.includes(att)) destroyFleet(att);
  if (playerSide || foes.some((x) => x.f === S.player)) log(`Морской бой (${SEA[z].name}): ${res.won ? FK[attF].name : FK[defF].name} побеждает. Потери: ${FK[attF].name} — ${lostA} кор., ${FK[defF].name} — ${lostD} кор.`, (res.won === (playerSide === "a")) ? "good" : "war");
  if (playerSide && !res.shown) {
    const win = res.won === (playerSide === "a");
    await modal(`<h2>${win ? "Победа на море!" : "Поражение на море"}</h2><p>Потоплено и захвачено кораблей: у нападавших ${lostA}, у защитников ${lostD}.</p>`, [{ t: "Продолжить", cls: "primary" }]);
  }
  renderAll();
  return res.won;
}

// ---------------- ИИ ----------------
async function aiTurn(f) {
  const my = provsOf(f);
  if (!my.length) return;
  const myPow = factionPower(f);
  await aiDiplomacy(f);
  if (Math.random() < 0.07 && warsOf(f).length < 2) {
    const defPow = (g) => factionPower(g) + alliesOf(g).filter((c) => c !== f).reduce((t, c) => t + factionPower(c) * 0.5, 0);
    const cands = neighborFactions(f).filter((g) => !atWar(f, g) && !allied(f, g) && rel(f, g) < 20 && myPow > defPow(g) * 1.4 * (1 + Math.max(0, rel(f, g)) / 40) * (trading(f, g) ? 1.25 : 1));
    if (cands.length) {
      const g = cands.sort((x, y) => defPow(x) + rel(f, x) * 30 - defPow(y) - rel(f, y) * 30)[0];
      await declareWar(f, g);
      if (g === S.player) await modal(`<h2>Война!</h2><p>Держава <b>${esc(FK[f].name)}</b> объявила вам войну.</p>`, [{ t: "К оружию", cls: "danger" }]);
    }
  }
  for (const g of warsOf(f)) if (g !== S.player && S.year - S.wars[warKey(f, g)] >= 6 && Math.random() < 0.12 + Math.max(0, rel(f, g) + 30) / 300) makePeace(f, g);
  const enemies = warsOf(f);
  // войска
  const front = my.filter((i) => NB[i].some((j) => enemies.includes(S.prov[j].o)));
  const ro = rosterOf(f);
  for (let n = 0; n < 2; n++) {
    const pi = front.length ? pick(front) : my[0];
    let army = armiesAt(pi).find((x) => x.f === f);
    if (army && army.units.length >= MAX_UNITS - 2) continue;
    const ri = Math.floor(Math.random() * ro.length);
    const cost = priceOf(f, ri);
    if (S.gold[f] < cost + 200) break;
    S.gold[f] -= cost;
    if (!army) army = newArmy(f, pi, [], false);
    army.units.push(makeUnit(f, ri));
  }
  // корабли
  const nv = navyOf(f), coastal = my.filter((i) => PS[i].length);
  const shipsN = fleetsOf(f).reduce((t, x) => t + x.ships.length, 0);
  if (nv.length && coastal.length && shipsN < clamp(coastal.length * 2, 2, 14) && S.gold[f] > 900 && Math.random() < 0.35) {
    const pi = coastal.includes(my[0]) ? my[0] : pick(coastal);
    const ri = Math.floor(Math.random() * nv.length);
    if (S.gold[f] >= shipPrice(f, ri) + 300) {
      S.gold[f] -= shipPrice(f, ri);
      let fl = S.fleets.find((x) => x.f === f && x.p === pi && x.ships.length < MAX_SHIPS);
      if (!fl) { fl = { id: S.nextId++, f, p: pi, s: -1, ships: [], mp: 0, cargo: null }; S.fleets.push(fl); }
      fl.ships.push(makeShip(f, ri));
    }
  }
  // флоты: домой, разгрузка, охота
  for (const fl of fleetsOf(f).slice()) {
    if (!S.fleets.includes(fl)) continue;
    if (fl.p >= 0 && fl.cargo) unloadDocked(fl);
    if (fl.s >= 0 && fl.mp > 0) {
      const reach = seaReach(fl);
      let best = null, bestJ = -1;
      for (const [z, path] of reach) for (const j of SEA[z].coast) if (S.prov[j].o === f && path.length < fl.mp && (!best || path.length < best.length)) { best = path; bestJ = j; }
      if (best) { if ((await sail(fl, best)) && S.fleets.includes(fl)) { dock(fl, bestJ); if (fl.cargo && S.fleets.includes(fl)) unloadDocked(fl); } }
      continue;
    }
    if (fl.p >= 0 && enemies.length && !fl.cargo && fl.mp > 0) {
      const mine = shipsPower(f, fl.ships);
      for (const [z, path] of seaReach(fl)) {
        const foes = enemyFleetsIn(z, f);
        if (foes.length && path.length && foes.reduce((t, x) => t + shipsPower(x.f, x.ships), 0) < mine * 0.8) { await sail(fl, path); break; }
      }
      // патруль у вражеских берегов
      if (S.fleets.includes(fl) && fl.p >= 0 && fl.mp === FLEET_MP && Math.random() < 0.4) {
        const opts = [...seaReach(fl)].filter(([z, path]) => path.length && !enemyFleetsIn(z, f).length && SEA[z].coast.some((j) => atWar(f, S.prov[j].o)));
        if (opts.length) await sail(fl, pick(opts)[1]);
      }
    }
  }
  // армии по суше
  // помощь своим осаждённым городам и вылазки
  for (const pi of my) {
    const bs = besiegers(pi).find((b) => b.f !== f);
    if (!bs) continue;
    const bp = armyPower(bs);
    const inside = armiesAt(pi).find((x) => x.f === f && !x.moved);
    const helper = inside && armyPower(inside, true) > bp * 1.2 ? inside : NB[pi].map((j) => armiesAt(j).find((x) => x.f === f && !x.moved && x.siege == null)).find((x) => x && armyPower(x, true) > bp * 1.3);
    if (helper && S.armies.includes(bs)) await fieldBattle(helper, bs, pi);
  }
  for (const a of armiesOf(f)) {
    if (a.moved || a.p < 0 || !S.armies.includes(a)) continue;
    const ap = armyPower(a, true);
    if (a.siege != null) {
      const pi = a.siege, e = Math.min(2, (S.prov[pi].siege ? S.prov[pi].siege.t : 0) + (has(a.gen, "engineer") ? 1 : 0));
      if (ap > defensePower(pi) * wallMult(S.prov[pi].walls, e) * 1.25) await attack(a, pi, { equip: e });
      a.moved = true;
      continue;
    }
    const targets = NB[a.p].filter((j) => atWar(f, S.prov[j].o));
    if (targets.length) {
      let best = -1, bestR = 0;
      for (const j of targets) { const r = ap / (defensePower(j) || 1); if (r > bestR) { bestR = r; best = j; } }
      if (best >= 0 && bestR > 1.25 && a.units.length >= 3) { await aiEngage(a, best); continue; }
    }
    if (!enemies.length) continue;
    if ((!targets.length || Math.random() < 0.4) && (await tryLanding(a, f, ap))) continue;
    if (targets.length) continue;
    const step = stepToward(a.p, f, (i) => NB[i].some((j) => enemies.includes(S.prov[j].o)));
    if (step >= 0) {
      const other = armiesAt(step).find((x) => x.f === f);
      if (other) { if (other.units.length + a.units.length <= MAX_UNITS) { other.units.push(...a.units); mergeGen(other, a); S.armies = S.armies.filter((x) => x !== a); } }
      else { a.p = step; a.moved = true; }
    }
  }
}
async function tryLanding(a, f, ap) {
  const fl = S.fleets.find((x) => x.f === f && x.p === a.p && !x.cargo && x.mp >= 1 && x.ships.length);
  if (!fl || a.units.length < 4) return false;
  let plan = null, bestR = 1.3;
  for (const [z, path] of seaReach(fl)) for (const j of SEA[z].coast) {
    if (!atWar(f, S.prov[j].o) || NB[a.p].includes(j)) continue;
    const r = (ap * 0.9) / (defensePower(j) || 1);
    if (r > bestR) { bestR = r; plan = { path, j }; }
  }
  if (!plan) return false;
  embark(a, fl);
  const ok = await sail(fl, plan.path);
  if (ok && S.fleets.includes(fl) && fl.cargo === a.id) {
    log(`Десант: ${FK[f].name} высаживается у ${P[plan.j].name}`, S.prov[plan.j].o === S.player ? "war" : "");
    await aiEngage(a, plan.j);
  }
  return true;
}
async function aiEngage(a, j) {
  const w = S.prov[j].walls || 0;
  if (S.prov[j].siege && S.prov[j].siege.f === a.f) { startSiege(a, j); return; }
  if (!w) return attack(a, j);
  const ap = armyPower(a, true);
  const storm = ap > defensePower(j) * wallMult(w, has(a.gen, "engineer") ? 1 : 0) * 1.25;
  if (!storm && j !== undefined && S.prov[j].o === S.player) await modal(`<h2>Осада!</h2><p>Держава <b>${esc(FK[a.f].name)}</b> осадила ваш город <b>${esc(P[j].name)}</b> (${WALL_NAMES[w]}). Без помощи он продержится около ${holdYears(w)} лет.</p><p class=muted>Снять осаду можно вылазкой армии из города или подведя армию из соседней провинции.</p>`, [{ t: "Понятно" }]);
  return engage(a, j, storm ? "storm" : "siege");
}
function defensePower(j) {
  const o = S.prov[j].o;
  const ds = armiesAt(j).filter((x) => x.f === o);
  return (ds.reduce((t, x) => t + unitsPower(x.f, x.units), 0) + unitsPower(o, garrison(j))) * 1.15 * genMult(bestGen(ds));
}
function stepToward(from, f, goal) {
  if (goal(from)) return -1;
  const prev = new Map([[from, -1]]);
  const q = [from];
  while (q.length) {
    const c = q.shift();
    for (const j of NB[c]) {
      if (prev.has(j) || S.prov[j].o !== f) continue;
      prev.set(j, c);
      if (goal(j)) { let s = j; while (prev.get(s) !== from) s = prev.get(s); return s; }
      q.push(j);
    }
  }
  return -1;
}

async function endTurn() {
  if (busy || aiRunning) return;
  clearSel();
  $("endBtn").disabled = true;
  aiRunning = true;
  for (const f of FACTIONS) {
    if (f.key === S.player || !alive(f.key)) continue;
    await aiTurn(f.key);
  }
  aiRunning = false;
  for (const f of FACTIONS) {
    if (!alive(f.key)) continue;
    S.gold[f.key] += income(f.key);
    if (S.gold[f.key] < 0 && f.key !== S.player) { const a = pick(armiesOf(f.key)); if (a) a.units.pop(); S.gold[f.key] = 0; }
  }
  // перерезанные и восстановленные пути игрока
  S.cut ||= {};
  for (const g of tradersOf(S.player)) {
    const ok = !!deal(S.player, g).path;
    if (!ok && !S.cut[g]) log(`Торговый путь к державе ${FK[g].name} перерезан — доход с договора не идёт`, "war");
    if (ok && S.cut[g]) log(`Торговый путь к державе ${FK[g].name} снова открыт`, "good");
    S.cut[g] = ok ? 0 : 1;
  }
  const fed = {};
  if (S.gold[S.player] < 0) log("Казна пуста! Содержание войск и флота больше дохода — распустите часть.", "war");
  for (const a of S.armies) {
    a.moved = false;
    if (a.p >= 0 && S.prov[a.p].o === a.f && !S.prov[a.p].siege) for (const u of a.units) u.men = Math.min(u.max, Math.round(u.men + u.max * ((fed[a.f] ??= hasGood(a.f, "grain")) ? 0.18 : 0.12)));
  }
  for (const fl of S.fleets) {
    fl.mp = FLEET_MP;
    if (fl.p >= 0 && S.prov[fl.p].o === fl.f) for (const s of fl.ships) s.hp = Math.min(s.max, Math.round(s.hp + s.max * 0.25));
  }
  driftRelations();
  // полководцы стареют
  for (const a of S.armies) {
    if (!a.gen) { a.gen = newGeneral(a.f); if (a.f === S.player) log(`Армию возглавил ${a.gen.name}`); continue; }
    a.gen.age++;
    if (a.gen.age > 55 && Math.random() < (a.gen.age - 55) * 0.012) {
      const old = a.gen; a.gen = newGeneral(a.f);
      if (a.f === S.player || old.hist) log(`${old.name} умер в возрасте ${old.age}. ${a.f === S.player ? `Армию возглавил ${a.gen.name}` : `(${FK[a.f].name})`}`, a.f === S.player ? "war" : "");
    }
  }
  // осады
  for (let i = 0; i < S.prov.length; i++) {
    const st = S.prov[i];
    if (!st.siege) continue;
    if (!besiegers(i).length || !atWar(st.siege.f, st.o)) { liftSiege(i, `Осада ${P[i].name} закончилась`); continue; }
    st.siege.t++;
    for (const d of armiesAt(i).filter((x) => x.f === st.o)) for (const u of d.units) u.men = Math.max(1, Math.round(u.men * 0.9));
    if (st.siege.t >= holdYears(st.walls)) surrender(i);
    else if (st.o === S.player || st.siege.f === S.player) log(`${P[i].name}: осада, год ${st.siege.t} из ~${holdYears(st.walls)}. Снаряжение: ${EQUIP_NAMES[Math.min(2, st.siege.t)]}`, st.o === S.player ? "war" : "");
  }
  // армии в чужих землях без осады — уходят домой
  for (const a of S.armies) {
    if (a.p < 0 || S.prov[a.p].o === a.f || a.siege === a.p) continue;
    a.siege = null;
    const back = NB[a.p].find((j) => S.prov[j].o === a.f);
    if (back !== undefined) a.p = back; else a.units = [];
  }
  S.armies = S.armies.filter((a) => a.units.length);
  S.fleets = S.fleets.filter((x) => x.ships.length);
  for (const p of S.prov) { p.rec = 0; p.dev = 0; p.srec = 0; p.wb = 0; }
  S.year += 1; if (S.year === 0) S.year = 1;
  const mine = provsOf(S.player).length;
  if (!mine) {
    await modal(`<h2>Ваша держава пала</h2><p>${esc(FK[S.player].name)} больше не существует.</p>`, [{ t: "В главное меню", cls: "primary" }]);
    localStorage.removeItem(SAVE); location.reload(); return;
  }
  if (mine >= 60 && !S.won) {
    S.won = true;
    await modal(`<h2>Великая держава!</h2><p>Под вашей властью ${mine} провинций — история запомнит ваше имя. Можно продолжать завоевания.</p>`, [{ t: "Продолжить", cls: "primary" }]);
  }
  save(); renderAll();
}

// ---------------- интерфейс ----------------
function renderTop() {
  const f = FK[S.player];
  const inc = income(S.player), b = budget(S.player);
  const bt = [`Налоги: +${b.tax}`, `Роскошь (видов: ${luxCount(S.player)}): +${b.lux}`, `Рудники: +${b.mines}`, `Торговля: +${b.trade}`, `Пошлины с чужих караванов: +${b.toll}`, `Содержание войск и флота: −${b.up}`].join("\n");
  $("top").innerHTML = `<span class="fl" style="background:${f.color}"></span><span class="nm" title="${esc(f.name)}">${esc(f.name)}</span>
    <span class="st">📅 ${fmtYear(S.year)}</span>
    <span class="st" title="${bt}">💰 ${S.gold[S.player]} <span style="color:${inc >= 0 ? "#9be29b" : "#ff9b8a"}">(${inc >= 0 ? "+" : ""}${inc})</span></span>
    <span class="st opt" title="Провинции">🏛 ${provsOf(S.player).length}<span class="lbl"> пров.</span></span>
    <span class="st opt" title="Корабли">⛵ ${fleetsOf(S.player).reduce((t, x) => t + x.ships.length, 0)}<span class="lbl"> кор.</span></span>
    <span class="st long opt" title="Войны: ${warsOf(S.player).map((g) => esc(FK[g].name)).join(", ") || "нет"}">⚔ <span class="lbl">войны: </span>${warsOf(S.player).map((g) => esc(FK[g].name)).join(", ") || "нет"}</span>
    ${alliesOf(S.player).length ? `<span class="st long opt" title="Союзы: ${alliesOf(S.player).map((g) => esc(FK[g].name)).join(", ")}">🤝 <span class="lbl">союзы: </span>${alliesOf(S.player).map((g) => esc(FK[g].name)).join(", ")}</span>` : ""}
    <span class="sp"></span>
    <button id="tradeBtn" title="Торговля: договоры, товары, партнёры">🐪 <span class="lbl">Торговля </span>+${b.trade + b.toll}</button>
    <button id="pathBtn" title="Показать на карте товары и торговые пути" ${showPaths ? 'class="primary"' : ""}>🗺 <span class="lbl">Пути</span></button>
    <button id="powBtn" title="Дипломатия">🤝 <span class="lbl">Дипломатия</span></button>
    <button id="helpBtn" title="Как играть">❓<span class="lbl"> Как играть</span></button>
    <button id="menuBtn">Меню</button>
    <button id="endBtn" class="primary">Конец хода ▶</button>`;
  $("endBtn").onclick = endTurn;
  $("powBtn").onclick = showPowers;
  $("tradeBtn").onclick = () => { if (tut) tut.b.trade = 1; tradeModal(); };
  $("helpBtn").onclick = helpModal;
  $("pathBtn").onclick = () => { showPaths = !showPaths; renderTop(); draw(); };
  $("menuBtn").onclick = async () => {
    const v = await modal("<h2>Меню</h2><p>Игра сохраняется автоматически.</p>", [{ t: "Закрыть", v: 0 }, { t: "Новая игра", v: 1, cls: "danger" }]);
    if (v === 1) { localStorage.removeItem(SAVE); location.reload(); }
  };
}
function renderLog() { $("log").innerHTML = S.log.slice(0, 40).map((l) => `<div class="${l.cls}">${esc(l.t)}</div>`).join(""); }
function renderSide() {
  const box = $("side");
  if (sel.army) return renderArmy(box, sel.army);
  if (sel.fleet) return renderFleet(box, sel.fleet);
  if (sel.sea >= 0) return renderSea(box, sel.sea);
  if (sel.prov < 0) { box.classList.remove("on"); return; }
  box.classList.add("on");
  const i = sel.prov, p = P[i], st = S.prov[i], f = FK[st.o], mine = st.o === S.player;
  let h = `<h3>${esc(p.name)}</h3><div class="row"><span><b style="color:${f.color}">■</b> ${esc(f.name)}</span><span class=muted>${REGIONS[f.region]}</span></div>
    <div class="muted" style="margin:4px 0 6px">${esc(f.note)}</div>
    <div class="row"><span>Богатство</span><span>${"★".repeat(p.w)}${"☆".repeat(5 - p.w)}</span></div>
    <div class="row"><span>Развитие города</span><span>${st.lvl} / 3</span></div>
    <div class="row"><span>Стены</span><span>${st.walls ? "🏰 " : ""}${WALL_NAMES[st.walls]}</span></div>
    ${st.siege ? `<div class="row" style="color:#ff9b8a"><span>Осада</span><span>${esc(FK[st.siege.f].name)}, год ${st.siege.t} из ~${holdYears(st.walls)}</span></div>` : ""}
    <div class="row"><span>Гавань</span><span>${PS[i].length ? "⚓ " + PS[i].map((z) => SEA[z].name).join(", ") : "нет"}</span></div>
    <div class="row" style="gap:10px"><span>Товары</span><span style="text-align:right">${gList(goodsAt(i))}</span></div>
    ${st.mkt ? '<div class="row"><span>Рынок</span><span>🐪 есть</span></div>' : ""}
    <div class="row"><span>Доход</span><span>${provIncome(i) + mineIncome(i)} в год</span></div>`;
  const here = armiesAt(i), fl = S.fleets.filter((x) => x.p === i);
  if (here.length || fl.length) h += `<div class="sec"><b>Войска и флот</b>${here.map((a) => `<div class="row"><a href="#" data-army="${a.id}" style="color:#ffe08a">${esc(FK[a.f].name)}: ${a.units.length} отрядов${a.gen ? " · " + esc(a.gen.name) : ""}</a><span>сила ${Math.round(armyPower(a))}</span></div>`).join("")}${fl.map((x) => `<div class="row"><a href="#" data-fleet="${x.id}" style="color:#9fd4ff">⛵ флот: ${x.ships.length} кораблей</a><span>сила ${Math.round(shipsPower(x.f, x.ships))}</span></div>`).join("")}</div>`;
  if (mine) {
    const cost = devPrice(S.player, st);
    const wcost = wallPrice(S.player, st);
    h += `<div class="sec"><b>Строительство</b><div class="row"><span>Развить город → ур. ${st.lvl + 1}</span><button id="devBtn" ${st.lvl >= 3 || st.dev || S.gold[S.player] < cost ? "disabled" : ""}>${st.lvl >= 3 ? "максимум" : cost + " 💰"}</button></div>
      <div class="row"><span>${st.walls >= 3 ? "Стены: максимум" : `Стены → ${WALL_NAMES[st.walls + 1]}`}</span><button id="wallBtn" ${st.walls >= 3 || st.wb || st.siege || S.gold[S.player] < wcost ? "disabled" : ""}>${st.walls >= 3 ? "—" : wcost + " 💰"}</button></div>
      <div class="row"><span title="+1 торговый договор для державы и +25 💰 в год">Рынок <span class=muted>(+1 договор, +25 💰)</span></span><button id="mktBtn" ${st.mkt || st.siege || S.gold[S.player] < marketCost ? "disabled" : ""}>${st.mkt ? "построен" : marketCost + " 💰"}</button></div></div>`;
    const ro = rosterOf(S.player);
    const army = here.find((a) => a.f === S.player);
    const full = army && army.units.length >= MAX_UNITS;
    h += `<div class="sec"><b>Найм войск</b> <span class=muted>(до 2 в год${st.rec ? `, нанято ${st.rec}` : ""})</span><ul class="ulist">`;
    ro.forEach(([n, c, ov], ri) => {
      const s = { ...CLASSES[c], ...(ov || {}) }, cst = priceOf(S.player, ri);
      h += `<li><span title="атака ${s.atk}, защита ${s.def}${s.rng ? ", стрельба " + s.rng : ""}, мораль ${s.mor}">${icon(c)} ${esc(n)} <span class=muted>×${s.men}</span></span><button data-rec="${ri}" ${S.gold[S.player] < cst || st.rec >= 2 || full ? "disabled" : ""}>${cst} 💰</button></li>`;
    });
    h += `</ul></div>`;
    const nv = navyOf(S.player);
    if (PS[i].length && nv.length) {
      const myFl = fl.find((x) => x.f === S.player);
      const sfull = myFl && myFl.ships.length >= MAX_SHIPS;
      h += `<div class="sec"><b>Верфь</b> <span class=muted>(до 2 кораблей в год)</span><ul class="ulist">`;
      nv.forEach(([n, c, ov], ri) => {
        const s = { ...SHIPS[c], ...(ov || {}) }, cst = shipPrice(S.player, ri);
        h += `<li><span title="корпус ${s.hull}, экипаж ${s.crew}, таран ${s.ram}, абордаж ${s.board}${s.rng ? ", стрелки " + s.rng : ""}, скорость ${s.spd}">⛵ ${esc(n)}</span><button data-ship="${ri}" ${S.gold[S.player] < cst || st.srec >= 2 || sfull ? "disabled" : ""}>${cst} 💰</button></li>`;
      });
      h += `</ul></div>`;
    } else if (PS[i].length) h += `<div class="sec muted">Ваш народ не строит морских кораблей.</div>`;
  } else {
    const g = st.o, war = atWar(S.player, g), v = rel(S.player, g);
    h += `<div class="sec"><b>Дипломатия</b>
      <div class="row"><span>Статус</span><span style="color:${war ? "#ff9b8a" : allied(S.player, g) ? "#7be07b" : "#ddd"}">${war ? "война" : allied(S.player, g) ? "🤝 союз" : "мир"}${trading(S.player, g) ? " · 📜 торговля" : ""}</span></div>
      <div class="row"><span>Отношения</span><span style="color:${relColor(v)}">${relName(v)} (${Math.round(v)})</span></div>
      <div class="row"><span>Сила державы</span><span>${Math.round(factionPower(g))} (ваша ${Math.round(factionPower(S.player))})</span></div>
      ${alliesOf(g).length ? `<div class="row"><span>Её союзники</span><span>${alliesOf(g).map((c) => esc(FK[c].name)).join(", ")}</span></div>` : ""}
      <div style="margin-top:6px"><button id="dipBtn" class="primary">🤝 Переговоры</button></div></div>`;
  }
  box.innerHTML = h;
  bindLinks(box);
  box.querySelectorAll("[data-rec]").forEach((el) => (el.onclick = () => recruit(i, +el.dataset.rec)));
  box.querySelectorAll("[data-ship]").forEach((el) => (el.onclick = () => buildShip(i, +el.dataset.ship)));
  if ($("wallBtn")) $("wallBtn").onclick = () => { const c = wallPrice(S.player, st); S.gold[S.player] -= c; st.walls++; st.wb = 1; log(`${p.name}: построены ${WALL_NAMES[st.walls]}`, "good"); save(); renderAll(); };
  if ($("devBtn")) $("devBtn").onclick = () => { const c = devPrice(S.player, st); S.gold[S.player] -= c; st.lvl++; st.dev = 1; log(`${p.name}: город развит до уровня ${st.lvl}`, "good"); save(); renderAll(); };
  if ($("mktBtn")) $("mktBtn").onclick = () => { S.gold[S.player] -= marketCost; st.mkt = 1; log(`${p.name}: открыт рынок — можно заключить ещё один торговый договор`, "good"); save(); renderAll(); };
  if ($("dipBtn")) $("dipBtn").onclick = () => diploModal(st.o);
}
function bindLinks(box) {
  box.querySelectorAll("[data-army]").forEach((el) => (el.onclick = (e) => { e.preventDefault(); selectArmy(armyById(+el.dataset.army)); }));
  box.querySelectorAll("[data-fleet]").forEach((el) => (el.onclick = (e) => { e.preventDefault(); selectFleet(fleetById(+el.dataset.fleet)); }));
}
function renderArmy(box, a) {
  box.classList.add("on");
  const f = FK[a.f], mine = a.f === S.player;
  const dockFl = mine && a.p >= 0 ? S.fleets.find((x) => x.f === a.f && x.p === a.p && !x.cargo) : null;
  let h = `<h3>Армия: ${esc(f.name)}</h3><div class="row"><span>${a.siege != null ? "Осаждает" : "Стоит в"}</span><span>${esc(P[a.p].name)}</span></div>
    <div class="row"><span>Сила</span><span>${Math.round(armyPower(a))}</span></div>
    <div class="sec" style="margin-top:4px"><b>Полководец</b><div style="margin-top:3px">${genHtml(a.gen)}</div>${a.gen ? `<div class=muted>Опыт: ${a.gen.xp} / ${a.gen.stars * 2} до новой звезды · в бою командует отрядом ⭐</div>` : ""}</div>
    ${mine ? `<div class="muted">${a.moved ? "Уже ходила в этом году." : "Щёлкните подсвеченную соседнюю провинцию."} Отряды пополняются на своей земле.</div>` : ""}
    ${a.siege != null ? `<div class="sec" style="border-color:#8e2b22"><b>🏕 Осада: ${esc(P[a.siege].name)}</b><div class="muted">Год ${S.prov[a.siege].siege ? S.prov[a.siege].siege.t : 0} из ~${holdYears(S.prov[a.siege].walls)}. Снаряжение: ${EQUIP_NAMES[Math.min(2, S.prov[a.siege].siege ? S.prov[a.siege].siege.t : 0)]}. Уйти — щёлкнуть соседнюю провинцию.</div>${mine && !a.moved ? `<div style="margin-top:6px"><button id="stormBtn" class="danger">⚔ Штурм</button></div>` : ""}</div>` : ""}
    ${mine && a.siege == null && a.p >= 0 && besiegers(a.p).some((b) => b.f !== a.f) && !a.moved ? `<div style="margin:8px 0"><button id="sallyBtn" class="danger">⚔ Вылазка против осаждающих</button></div>` : ""}
    ${dockFl && !a.moved ? `<div style="margin:8px 0"><button id="embBtn" class="primary">⛵ Погрузить на флот (${dockFl.ships.length} кор.)</button></div>` : mine && PS[a.p].length && !a.moved ? `<div class="muted" style="margin-top:6px">Чтобы плыть, нужен ваш флот в этой гавани — постройте корабль на верфи.</div>` : ""}
    <ul class="ulist">`;
  a.units.forEach((u, k) => { h += `<li><span>${icon(u.c)} ${esc(u.n)}</span><span><span class="bar"><i style="width:${(100 * u.men) / u.max}%"></i></span> ${u.men}${mine ? ` <button data-dis="${k}" title="Распустить">✕</button>` : ""}</span></li>`; });
  h += `</ul>`;
  if (mine) h += `<div class="muted" style="margin-top:8px">Содержание: ${Math.round(a.units.reduce((t, u) => t + costOf(a.f, u.r) * 0.08, 0))} 💰 в год</div>`;
  box.innerHTML = h;
  box.querySelectorAll("[data-dis]").forEach((el) => (el.onclick = () => {
    a.units.splice(+el.dataset.dis, 1);
    if (!a.units.length) { S.armies = S.armies.filter((x) => x !== a); clearSel(); }
    save(); renderAll();
  }));
  if ($("stormBtn")) $("stormBtn").onclick = async () => { const pi = a.siege; await attack(a, pi, { equip: Math.min(2, S.prov[pi].siege ? S.prov[pi].siege.t : 0) }); clearSel(); sel.prov = pi; save(); renderAll(); };
  if ($("sallyBtn")) $("sallyBtn").onclick = async () => { const pi = a.p; await fieldBattle(a, besiegers(pi).find((b) => b.f !== a.f), pi); clearSel(); sel.prov = pi; save(); renderAll(); };
  if ($("embBtn")) $("embBtn").onclick = () => { embark(a, dockFl); log(`Армия погружена на флот в ${P[dockFl.p].name}`, "good"); selectFleet(dockFl); save(); renderAll(); };
}
function renderFleet(box, fl) {
  box.classList.add("on");
  const f = FK[fl.f], mine = fl.f === S.player;
  const army = fl.cargo && armyById(fl.cargo);
  let h = `<h3>⛵ Флот: ${esc(f.name)}</h3>
    <div class="row"><span>${fl.s >= 0 ? "В море" : "В гавани"}</span><span>${esc(fl.s >= 0 ? SEA[fl.s].name : P[fl.p].name)}</span></div>
    <div class="row"><span>Сила</span><span>${Math.round(shipsPower(fl.f, fl.ships))}</span></div>
    ${mine ? `<div class="row"><span>Ходов по морю</span><span>${fl.mp} / ${FLEET_MP}</span></div>` : ""}
    <ul class="ulist">`;
  fl.ships.forEach((s, k) => {
    const st = shipStats(fl.f, s);
    h += `<li><span title="таран ${st.ram}, абордаж ${st.board}, стрелки ${st.rng}, скорость ${st.spd}">⛵ ${esc(s.n)}</span><span><span class="bar"><i style="width:${(100 * s.hp) / s.max}%"></i></span>${mine ? ` <button data-dis="${k}" title="Распустить">✕</button>` : ""}</span></li>`;
  });
  h += `</ul>`;
  if (army) {
    h += `<div class="sec"><b>На борту армия</b> (${army.units.length} отрядов, сила ${Math.round(unitsPower(army.f, army.units))})`;
    if (mine) {
      if (fl.p >= 0) h += `<div style="margin-top:6px"><button id="unlBtn">Высадить в ${esc(P[fl.p].name)}</button></div>`;
      else h += `<div class="muted">${army.moved ? "Армия уже действовала в этом году." : "Щёлкните подсвеченный берег — высадка (красный — нападение)."}</div>`;
    }
    h += `</div>`;
  } else if (mine && fl.p >= 0) h += `<div class="muted" style="margin-top:6px">Чтобы перевезти армию, выберите армию в этой провинции и нажмите «Погрузить на флот».</div>`;
  if (mine) h += `<div class="muted" style="margin-top:8px">Корабли чинятся в своей гавани. Содержание: ${Math.round(fl.ships.reduce((t, s) => t + shipCost(fl.f, s.r) * 0.08, 0))} 💰 в год</div>`;
  box.innerHTML = h;
  box.querySelectorAll("[data-dis]").forEach((el) => (el.onclick = () => {
    fl.ships.splice(+el.dataset.dis, 1);
    if (!fl.ships.length) { destroyFleet(fl); clearSel(); }
    save(); renderAll();
  }));
  if ($("unlBtn")) $("unlBtn").onclick = () => {
    if (unloadDocked(fl) === false) { modal(`<h2>Нет места</h2><p>В провинции уже стоит большая армия.</p>`, [{ t: "OK" }]); return; }
    selectFleet(fl); save(); renderAll();
  };
}
function renderSea(box, z) {
  box.classList.add("on");
  const fl = S.fleets.filter((x) => x.s === z);
  const coast = SEA[z].coast;
  const owners = [...new Set(coast.map((j) => S.prov[j].o))];
  box.innerHTML = `<h3>🌊 ${esc(SEA[z].name)}</h3>
    <div class="muted">Соседние моря: ${SEA[z].nb.map((n) => esc(SEA[n].name)).join(", ") || "нет"}</div>
    <div class="sec"><b>Флоты</b>${fl.length ? fl.map((x) => `<div class="row"><a href="#" data-fleet="${x.id}" style="color:#9fd4ff">${esc(FK[x.f].name)}: ${x.ships.length} кор.</a><span>сила ${Math.round(shipsPower(x.f, x.ships))}</span></div>`).join("") : '<div class="muted">нет</div>'}</div>
    <div class="sec"><b>Берега</b><div class="muted">${owners.map((o) => `<span style="color:${FK[o].color}">■</span> ${esc(FK[o].name)}`).join(" · ")}</div></div>`;
  bindLinks(box);
}
function recruit(pi, ri) {
  const cost = priceOf(S.player, ri);
  if (S.gold[S.player] < cost || S.prov[pi].rec >= 2) return;
  let army = armiesAt(pi).find((a) => a.f === S.player);
  if (army && army.units.length >= MAX_UNITS) return;
  S.gold[S.player] -= cost; S.prov[pi].rec++;
  if (!army) army = newArmy(S.player, pi, [], true);
  army.units.push(makeUnit(S.player, ri, 1));
  save(); renderAll();
}
function buildShip(pi, ri) {
  const cost = shipPrice(S.player, ri);
  if (S.gold[S.player] < cost || S.prov[pi].srec >= 2) return;
  let fl = S.fleets.find((x) => x.f === S.player && x.p === pi);
  if (fl && fl.ships.length >= MAX_SHIPS) return;
  S.gold[S.player] -= cost; S.prov[pi].srec++;
  if (!fl) { fl = { id: S.nextId++, f: S.player, p: pi, s: -1, ships: [], mp: 0, cargo: null }; S.fleets.push(fl); }
  fl.ships.push(makeShip(S.player, ri));
  save(); renderAll();
}
// ---------------- переговоры ----------------
async function diploModal(g) {
  const me = S.player;
  for (;;) {
    const v = rel(me, g), war = atWar(me, g), ally = allied(me, g), tr = trading(me, g);
    const acted = S.dipT[g] === S.year;
    const gift = Math.min(500, Math.max(150, Math.round(income(g) * 0.6 / 50) * 50));
    const enemiesForCall = warsOf(me).filter((e) => e !== g && !atWar(g, e) && !allied(g, e));
    const f = FK[g], dl = deal(me, g);
    const html = `<h2><span style="color:${f.color}">■</span> ${esc(f.name)}</h2><p class=muted>${esc(f.note)}</p>
      <table class=t>
        <tr><td>Статус</td><td style="color:${war ? "#ff9b8a" : ally ? "#7be07b" : "#ddd"}">${war ? `война с ${fmtYear(S.wars[warKey(me, g)])}` : ally ? "🤝 союз" : "мир"}${tr ? " · 📜 торговый договор" : ""}</td></tr>
        <tr><td>Отношения к вам</td><td><span class="bar" style="width:120px"><i style="width:${(v + 100) / 2}%;background:${relColor(v)}"></i></span> <span style="color:${relColor(v)}">${relName(v)} (${Math.round(v)})</span></td></tr>
        <tr><td>Сила</td><td>${Math.round(factionPower(g))} · ваша ${Math.round(factionPower(me))} · провинций ${provsOf(g).length}</td></tr>
        <tr><td>Союзники</td><td>${alliesOf(g).map((c) => esc(FK[c].name)).join(", ") || "нет"}</td></tr>
        <tr><td>Торговля</td><td>${war ? "невозможна: война" : `${tr ? "" : "<span class=muted>если подписать договор:</span><br>"}вы продаёте: ${gList(dl.give)}<br>вы получаете: ${gList(dl.get)}<br>${dl.path ? `доход <b>+${dl.inc} 💰</b> в год · ${esc(routeText(dl.path))}` : '<span style="color:#ff9b8a">нет пути: он перерезан войной или слишком далёк</span>'}`}</td></tr>
        <tr><td>Воюет с</td><td>${warsOf(g).map((c) => esc(FK[c].name)).join(", ") || "ни с кем"}</td></tr>
      </table>
      <p class=muted style="margin-top:8px">${acted ? "В этом году вы уже вели переговоры с этой державой." : "Одно предложение в год. Отношения растут от подарков, торговли и общих врагов, падают от войн и соседства."}</p>`;
    const b = [{ t: "Закрыть", v: "close" }];
    if (!acted && S.gold[me] >= gift) b.push({ t: `🎁 Подарок ${gift} 💰`, v: "gift" });
    if (tr && !ally) b.push({ t: "Разорвать торговлю", v: "untrade" });
    if (!war && !tr && !acted && dl.path) b.push({ t: "📜 Торговля", v: "trade" });
    if (!war && !ally && !acted) b.push({ t: "🤝 Союз", v: "ally", cls: "primary" });
    if (ally && enemiesForCall.length && !acted) b.push({ t: "⚔ Позвать в войну", v: "call", cls: "primary" });
    if (ally) b.push({ t: "Расторгнуть союз", v: "break" });
    if (war && !acted) { b.push({ t: "🕊 Мир", v: "peace", cls: "primary" }); if (S.gold[me] >= 500) b.push({ t: "🕊 Мир за 500 💰", v: "peace500" }); }
    if (!war) b.push({ t: "Объявить войну", v: "war", cls: "danger" });
    const c = await modal(html, b);
    if (c === "close") break;
    let msg = "";
    if (c === "war") { await askWar(g, FK[g].name); save(); renderAll(); continue; }
    if (c === "break") { breakAlliance(me, g, "расторгнут вами"); save(); renderAll(); continue; }
    if (c === "untrade") { delete S.trade[warKey(me, g)]; addRel(me, g, -8); log(`Торговый договор с державой ${f.name} расторгнут`); save(); renderAll(); continue; }
    if (c === "trade" && tradersOf(me).length >= tradeCap(me)) { await modal(`<h2>Нет свободных купцов</h2><p>Занято договоров: ${tradersOf(me).length} из ${tradeCap(me)}. Постройте рынок в одной из провинций (${marketCost} 💰) — он даёт ещё один договор.</p>`, [{ t: "Понятно" }]); continue; }
    S.dipT[g] = S.year;
    if (c === "gift") {
      S.gold[me] -= gift; const d = clamp(Math.round(gift / (income(g) + 150) * 30), 6, 25); addRel(me, g, d);
      msg = `Держава ${f.name} с благодарностью приняла дары. Отношения +${d}.`;
    } else if (c === "trade") {
      const need = 5 - Math.min(15, Math.round(deal(g, me).inc / 8)); // чем выгоднее им, тем охотнее
      if (v >= need || (v >= need - 15 && Math.random() < 0.4)) { signTrade(me, g); msg = `Договор подписан. Ваш доход: +${dl.inc} 💰 в год.`; }
      else { msg = `Отказ: держава ${f.name} не доверяет вам (отношения ${Math.round(v)}, нужно ${need}+). Помогут подарки.`; }
    } else if (c === "ally") {
      const common = warsOf(g).some((e) => atWar(me, e));
      const blocked = alliesOf(g).find((x) => atWar(me, x)) || warsOf(me).find((x) => allied(g, x));
      if (blocked) msg = `Отказ: держава ${f.name} не пойдёт против своего союзника ${FK[blocked].name}.`;
      else if (alliesOf(g).length >= 3) msg = `Отказ: у державы ${f.name} уже достаточно союзников.`;
      else if (v >= 50 && (common || v >= 70)) { makeAlliance(me, g); msg = `Союз заключён! Союзники зовут друг друга на помощь, когда на них нападают.`; }
      else { addRel(me, g, -3); msg = `Отказ: ${v < 50 ? `отношения недостаточно хорошие (сейчас ${Math.round(v)}, нужно 50+)` : "нет общих врагов — нужен общий враг или отношения 70+"}.`; }
    } else if (c === "call") {
      const list = enemiesForCall;
      const e = await modal(`<h2>Против кого позвать?</h2><p>Держава ${esc(f.name)} может вступить в одну из ваших войн:</p>`, list.map((x) => ({ t: FK[x].name, v: x })).concat([{ t: "Отмена", v: null }]));
      if (!e) { S.dipT[g] = undefined; continue; }
      const near = neighborFactions(g).includes(e);
      if (v >= 60 || (v >= 40 && near && rel(g, e) < 0) || (rel(g, e) <= -30 && Math.random() < 0.8)) { await declareWar(g, e); addRel(me, g, 5); msg = `Держава ${f.name} объявила войну державе ${FK[e].name}!`; }
      else { addRel(me, g, -5); msg = `Отказ: держава ${f.name} не хочет воевать с державой ${FK[e].name}${v < 60 ? ` (отношения ${Math.round(v)}, нужно 60+, или 40+ если враг — её сосед)` : ""}.`; }
    } else if (c === "peace" || c === "peace500") {
      const yrs = S.year - S.wars[warKey(me, g)], pay = c === "peace500";
      const ratio = factionPower(g) / Math.max(1, factionPower(me));
      const accept = ratio < 0.9 || (pay && (ratio < 1.5 || yrs >= 2)) || (yrs >= 5 && Math.random() < 0.4) || (v > -20 && yrs >= 2);
      if (accept) { if (pay) { S.gold[me] -= 500; S.gold[g] += 500; } makePeace(me, g); msg = `Мир заключён${pay ? " (выплачено 500 💰)" : ""}.`; }
      else msg = `Отказ: держава ${f.name} чувствует себя сильнее (её сила ${Math.round(factionPower(g))}, ваша ${Math.round(factionPower(me))}).`;
    }
    save(); renderAll();
    await modal(`<h2>${esc(f.name)}</h2><p>${esc(msg)}</p>`, [{ t: "OK" }]);
  }
  save(); renderAll();
}
async function showPowers() {
  const rows = FACTIONS.filter((f) => alive(f.key)).map((f) => ({ f, n: provsOf(f.key).length, sh: fleetsOf(f.key).reduce((t, x) => t + x.ships.length, 0), pw: Math.round(factionPower(f.key)) })).sort((a, b) => b.pw - a.pw);
  const st = (g) => (atWar(S.player, g) ? '<span style="color:#ff9b8a">война</span>' : allied(S.player, g) ? '<span style="color:#7be07b">союз</span>' : "мир") + (trading(S.player, g) ? " · торг." : "");
  const h = `<h2>Державы мира (${rows.length})</h2><p class=muted>Нажмите «🤝», чтобы вести переговоры с любой державой.</p><table class=t><tr><th></th><th>Держава</th><th>Пров.</th><th>Сила</th><th>С вами</th><th>Отношения</th><th></th></tr>
    ${rows.map((r) => { const v = rel(S.player, r.f.key), me = r.f.key === S.player; return `<tr><td><b style="color:${r.f.color}">■</b></td><td>${esc(r.f.name)}${me ? " <b>(вы)</b>" : ""}<div class=muted>${alliesOf(r.f.key).length ? "союзы: " + alliesOf(r.f.key).map((c) => esc(FK[c].name)).join(", ") : ""}</div></td><td>${r.n}</td><td>${r.pw}</td><td>${me ? "" : st(r.f.key)}</td><td>${me ? "" : `<span style="color:${relColor(v)}">${relName(v)} ${Math.round(v)}</span>`}</td><td>${me ? "" : `<button data-dip="${r.f.key}">🤝</button>`}</td></tr>`; }).join("")}</table>`;
  const p = modal(h, [{ t: "Закрыть" }]);
  $("mbox").querySelectorAll("[data-dip]").forEach((el) => (el.onclick = () => { $("modal").classList.remove("on"); diploModal(el.dataset.dip); }));
  await p;
}
// ---------------- окно торговли ----------------
async function tradeModal() {
  const me = S.player, t = trade(), own = t.own(me), imp = t.imp[me] || new Map(), b = budget(me);
  const mine = tradersOf(me).filter(alive).map((g) => [g, deal(me, g)]).sort((x, y) => y[1].inc - x[1].inc);
  const free = FACTIONS.map((f) => f.key).filter((g) => g !== me && alive(g) && !atWar(me, g) && !trading(me, g)).map((g) => [g, deal(me, g)]).filter(([, d]) => d.path);
  const score = ([, d]) => d.inc + d.get.filter((g) => !hasGood(me, g)).length * 12;
  free.sort((x, y) => score(y) - score(x));
  const goodRow = (g) => `<tr><td style="white-space:nowrap">${gIcon(g)} ${esc(gName(g))}</td><td>${own.has(g) ? `своё: ${own.get(g)} пров.` : imp.has(g) ? `привозит ${esc(FK[imp.get(g)].name)}` : '<span class=muted>нет</span>'}</td><td class=muted>${esc(GOODS[g][4])}</td></tr>`;
  const keys = Object.keys(GOODS), have = keys.filter((g) => hasGood(me, g)), miss = keys.filter((g) => !hasGood(me, g));
  const icons = (l) => l.map((g) => `<span title="${esc(gName(g))}">${gIcon(g)}</span>`).join(" ") || "—";
  const row = ([g, d], on) => `<tr><td><b style="color:${FK[g].color}">■</b> ${esc(FK[g].name)}<div class=muted>${d.path ? esc(routeText(d.path)) : '<span style="color:#ff9b8a">путь перерезан — дохода нет</span>'}</div></td><td>${icons(d.give)}</td><td>${icons(d.get)}</td><td style="white-space:nowrap">${d.path ? "+" + d.inc : on ? "0" : ""} 💰</td><td><button data-dip="${g}">🤝</button></td></tr>`;
  const head = "<tr><th>Держава и путь</th><th>Продаём</th><th>Получаем</th><th>Доход</th><th></th></tr>";
  const p = modal(`<h2>🐪 Торговля</h2>
    <p>Договоры: <b>+${b.trade} 💰</b> · пошлины с чужих караванов: <b>+${b.toll} 💰</b> · рудники: <b>+${b.mines} 💰</b> · роскошь: <b>+${b.lux} 💰</b></p>
    <h3 style="color:var(--gold);margin:10px 0 4px">Ваши договоры: ${tradersOf(me).length} из ${tradeCap(me)}</h3>
    ${mine.length ? `<table class=t>${head}${mine.map((r) => row(r, 1)).join("")}</table>` : "<p class=muted>Пока нет. Выберите партнёра ниже.</p>"}
    <p class=muted>Каждый рынок (${marketCost} 💰, строится в провинции) даёт ещё один договор. Вражеский флот в море и вражеские земли перерезают путь; ваш флот в том же море его охраняет.</p>
    <h3 style="color:var(--gold);margin:14px 0 4px">Самые выгодные новые партнёры</h3>
    <table class=t>${head}${free.slice(0, 8).map((r) => row(r, 0)).join("")}</table>
    <h3 style="color:var(--gold);margin:14px 0 4px">Ваши товары</h3>
    <table class=t>${have.map(goodRow).join("")}</table>
    ${miss.length ? `<p class=muted style="margin-top:8px">Чего не хватает: ${miss.map((g) => gIcon(g) + " " + esc(gName(g))).join(", ")}</p>` : ""}`, [{ t: "Закрыть" }]);
  $("mbox").scrollTop = 0;
  $("mbox").querySelectorAll("[data-dip]").forEach((el) => (el.onclick = () => { $("modal").classList.remove("on"); diploModal(el.dataset.dip); }));
  await p;
}
function renderAll() { renderTop(); renderSide(); renderLog(); draw(); }

function modal(html, buttons) {
  return new Promise((resolve) => {
    $("mbox").innerHTML = html + `<div class="btns">${buttons.map((b, i) => `<button data-i="${i}" class="${b.cls || ""}">${b.t}</button>`).join("")}</div>`;
    $("modal").classList.add("on");
    $("mbox").querySelectorAll(".btns button").forEach((el) => (el.onclick = () => {
      $("modal").classList.remove("on");
      const b = buttons[+el.dataset.i];
      resolve(b.v !== undefined ? b.v : true);
    }));
  });
}

// ---------------- как играть ----------------
const HELP = [
  ["🗺 Карта", "Зажмите левую кнопку мыши и тяните — карта двигается. Колесо — приблизить. Правая кнопка — снять выбор. Наведите на провинцию, чтобы узнать, чья она."],
  ["⚔ Движение и атака", "Ваши армии — кружки с <b>золотой каймой</b>, число внутри — сколько отрядов. <b style='color:#7CFC00'>Зелёная точка</b> — армия ещё может ходить в этом году.<br>1. Щёлкните свою армию — соседние провинции подсветятся.<br>2. Щёлкните <b>белую</b> — армия перейдёт, <b style='color:#ff9b8a'>красную</b> — нападёт.<br>Армия ходит раз в год и только в соседнюю провинцию."],
  ["🏰 Города за стенами", "<b>Осада</b> — дольше, но потерь меньше: город голодает, а вы строите таран и башни. <b>Штурм</b> — сразу, но с большими потерями."],
  ["🎖 Бой", "<b>Автобой</b> — итог сразу. <b>3D</b> — командуете сами: сначала расставьте отряды, затем нажмите кнопку начала боя.<br>Левая кнопка — выбрать отряд (рамкой — несколько, Ctrl+A — все). Правая — по земле: идти, по врагу: атаковать.<br>Камера: WASD или стрелки, Q и E — поворот, колесо — ближе. Пробел — пауза."],
  ["⛵ Море", "Армия и флот должны стоять в одной гавани: выберите армию → «Погрузить на флот». Затем щёлкните подсвеченное море, а оттуда — подсвеченный берег, чтобы высадиться."],
  ["🏛 Города и деньги", "Щёлкните свою провинцию: справа наём войск, развитие города, стены, рынок и верфь. Войска стоят денег каждый год — следите за доходом вверху."],
  ["🐪 Торговля и 🤝 дипломатия", "Кнопки вверху. Договоры приносят деньги и товары, рынки дают больше договоров. С соседями можно дружить, заключать союзы и мир."],
  ["▶ Конец хода", "Когда всё сделали, нажмите «Конец хода»: ходят остальные державы, наступает новый год, приходит доход."],
];
async function helpModal() {
  const inGame = !!S && $("game").classList.contains("on");
  const b = [{ t: "Закрыть", v: 0, cls: inGame ? "" : "primary" }];
  if (inGame) b.unshift({ t: "🎓 Пройти обучение", v: 1, cls: "primary" });
  const p = modal(`<h2>❓ Как играть</h2>${HELP.map(([t, x]) => `<h3 style="color:var(--gold);margin:12px 0 3px;font-size:16px">${t}</h3><div style="font-size:14px;line-height:1.5">${x}</div>`).join("")}`, b);
  $("mbox").scrollTop = 0;
  if ((await p) === 1) tutStart();
}

// ---------------- обучение ----------------
// done(b) — выполнен ли шаг; b — снимок игры на начало шага; glow — какую кнопку подсветить; ring — кольцо вокруг своей армии
const TUT_KEY = "tsarstva-tutorial";
const myArmy = () => armiesOf(S.player).find((a) => a.p >= 0 && !a.moved && a.siege == null) || armiesOf(S.player).find((a) => a.p >= 0);
const TUT = [
  { t: "Осмотритесь", x: "Зажмите левую кнопку мыши на карте и потяните. Колесом можно приблизить.", done: (b) => Math.abs(view.x - b.x) + Math.abs(view.y - b.y) > 40 || view.k !== b.k },
  { t: "Выберите армию", x: "Ваша армия — кружок с золотой каймой, сейчас вокруг неё кольцо. Щёлкните по ней.", ring: 1, done: () => sel.army && sel.army.f === S.player },
  { t: "Сделайте ход армией", x: "Соседние провинции подсветились. Щёлкните <b>белую</b>, чтобы перейти, или <b style='color:#ff9b8a'>красную</b>, чтобы напасть. Если подсветка пропала, снова щёлкните армию. Оставить армию дома тоже можно — нажмите «Дальше».", ring: 1, done: (b) => armiesOf(S.player).filter((a) => a.moved).length > b.moved || armiesOf(S.player).length < b.armies },
  { t: "Откройте свой город", x: "Щёлкните любую свою провинцию (золотая граница), но не по кружку армии.", done: () => !sel.army && !sel.fleet && sel.prov >= 0 && S.prov[sel.prov].o === S.player },
  { t: "Наймите отряд или постройте что-нибудь", x: "В панели справа нажмите кнопку с ценой: наём войск, развитие города, стены или рынок.", glow: "side", done: (b) => S.gold[S.player] < b.gold },
  { t: "Загляните в торговлю", x: "Кнопка с верблюдом вверху: ваши договоры, товары и выгодные партнёры.", glow: "tradeBtn", done: (b) => b.trade },
  { t: "Закончите ход", x: "Нажмите «Конец хода». Походят остальные державы, наступит новый год и придёт доход. Если на вас нападут, игра спросит, как вести бой: для начала выбирайте «Автобой».", glow: "endBtn", done: (b) => S.year !== b.year && !aiRunning },
  { t: "Готово!", x: "Теперь вы знаете основы. Морские походы, осады и бой в 3D описаны в «Как играть» — кнопка «❓» вверху.", glow: "helpBtn", last: 1, done: () => false },
];
let tut = null; // { i, b }
const tutMark = (v) => { try { localStorage.setItem(TUT_KEY, v); } catch {} };
const tutSeen = () => { try { return localStorage.getItem(TUT_KEY) === "done"; } catch { return true; } };
function tutGo(i) {
  if (i >= TUT.length) return tutEnd();
  const mine = armiesOf(S.player);
  tut = { i, b: { x: view.x, y: view.y, k: view.k, gold: S.gold[S.player], year: S.year, moved: mine.filter((a) => a.moved).length, armies: mine.length, trade: 0 } };
  if (i === 1 && myArmy()) { view.k = Math.max(view.k, 1.1); const p = P[myArmy().p]; view.x = cv.clientWidth / 2 - p.x * view.k; view.y = cv.clientHeight / 2 - p.y * view.k; }
  const s = TUT[i], box = $("tut");
  box.innerHTML = `<div class="muted">Обучение · ${i + 1} из ${TUT.length}</div><b>${s.t}</b><div class="tx">${s.x}</div><div class="tb">${s.last ? "" : '<button id="tutSkip">Пропустить обучение</button>'}<button id="tutNext" class="primary">${s.last ? "Играть" : "Дальше ▸"}</button></div>`;
  box.style.display = "block";
  if ($("tutSkip")) $("tutSkip").onclick = tutEnd;
  $("tutNext").onclick = () => tutGo(i + 1);
  tutGlow(); draw();
}
function tutGlow() {
  document.querySelectorAll(".tutglow").forEach((el) => el.classList.remove("tutglow"));
  if (tut && TUT[tut.i].glow) $(TUT[tut.i].glow)?.classList.add("tutglow");
}
function tutStart() { clearSel(); renderSide(); tutGo(0); }
function tutEnd() { tut = null; tutMark("done"); $("tut").style.display = "none"; tutGlow(); draw(); }
setInterval(() => {
  if (!tut || !S || busy || aiRunning || drag || !$("game").classList.contains("on")) return;
  if ($("modal").classList.contains("on")) return; // сначала ответить на вопрос игры
  if (TUT[tut.i].done(tut.b)) tutGo(tut.i + 1); else { tutGlow(); if (TUT[tut.i].ring) draw(); }
}, 350);

// ---------------- меню ----------------
function showScreen(id) { document.querySelectorAll(".screen").forEach((s) => s.classList.toggle("on", s.id === id)); }
function renderMenu() {
  const saved = load();
  $("contBox").innerHTML = saved ? `<button class="primary" id="contBtn">Продолжить: ${esc(FK[saved.player].name)}, ${fmtYear(saved.year)}</button>` : "";
  if (saved) $("contBtn").onclick = () => { S = saved; startGame(); };
  const counts = {};
  for (const p of PROVS) counts[p[3]] = (counts[p[3]] || 0) + 1;
  let h = "";
  REGIONS.forEach((rg, ri) => {
    const fs = FACTIONS.filter((f) => f.region === ri);
    h += `<h2>${rg}</h2><div class="fgrid">${fs.map((f) => `<div class="fcard" data-f="${f.key}"><div class="sw" style="background:${f.color}"></div><div><b>${esc(f.name)}</b><small>${esc(f.note)}</small><div class="meta">${counts[f.key] || 0} пров.${FLEET_START[f.key] ? " · ⛵ флот" : ""}</div></div></div>`).join("")}</div>`;
  });
  $("flist").innerHTML = h;
  $("flist").querySelectorAll(".fcard").forEach((el) => (el.onclick = async () => {
    if (saved) {
      const ok = await modal("<h2>Начать заново?</h2><p>Сохранённая игра будет заменена.</p>", [{ t: "Отмена", v: false }, { t: "Начать", v: true, cls: "primary" }]);
      if (!ok) return;
    }
    newGame(el.dataset.f); save(); startGame();
  }));
  $("menuHelp").onclick = helpModal;
  showScreen("menu");
}
function startGame() {
  if (!S.rel) initDiplomacy();
  S.dipT ||= {};
  for (const a of S.armies) if (a.gen === undefined) a.gen = newGeneral(a.f);
  showScreen("game");
  const cap = provsOf(S.player)[0] ?? 0;
  view.k = 0.55;
  view.x = cv.clientWidth / 2 - P[cap].x * view.k;
  view.y = cv.clientHeight / 2 - P[cap].y * view.k;
  renderAll();
  if (!tutSeen()) tutStart();
}

window.__game = { get S() { return S; }, get P() { return P; }, get SEA() { return SEA; }, get NB() { return NB; }, get PS() { return PS; }, attack, endTurn, selectArmy, selectFleet, orderMove, orderSail, seaBattle, diploModal, rel, allied, declareWar, trade, deal, budget, income, tradeModal, helpModal, get tut() { return tut; }, armyPos: (a) => { const [x, y] = armyPos(a); return [x * view.k + view.x, y * view.k + view.y]; }, provPos: (i) => [P[i].x * view.k + view.x, P[i].y * view.k + view.y], routeText, provsOf, tradersOf, newGame, startGame, trading, hasGood };

(async () => {
  try {
    await initGeo();
    renderMenu();
  } catch (e) {
    $("loading").textContent = "Не удалось загрузить карту: " + e.message + ". Нужен интернет.";
    console.error(e);
  }
})();
