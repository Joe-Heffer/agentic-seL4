// A small deterministic animation engine: every frame is a function of time.
// Episodes build a scene once; seek(t) then sets every element for time t.

export const C = {
  ground: '#0f4c4e', deep: '#0a3638', room: '#f2faf5', ink: '#12282a', agent: '#ffc93c',
  secret: '#e0246a', monitor: '#4fd8bd', supervisor: '#bfaef5', soft: '#c9ded6', white: '#ffffff',
};

const NS = 'http://www.w3.org/2000/svg';
const ease = (p) => (p < 0.5 ? 4 * p * p * p : 1 - (-2 * p + 2) ** 3 / 2);
const pop = (p) => 1 + 2.2 * (p - 1) ** 3 + 1.2 * (p - 1) ** 2;
const esc = (s) => String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;');
let ids = 0;

class Item {
  constructor(scene, x, y, html, apply) {
    this.scene = scene;
    this.base = { x, y, s: 1, r: 0, o: 0 };
    this.tracks = {};
    this.apply = apply;
    this.g = document.createElementNS(NS, 'g');
    this.g.innerHTML = html;
    scene.svg.append(this.g);
    scene.items.push(this);
  }

  // Move properties to new values, starting at time t and taking d seconds.
  to(props, t, d = 0.6, e = ease) {
    for (const [k, v] of Object.entries(props)) {
      (this.tracks[k] ??= []).push({ t, d, v, e });
      this.tracks[k].sort((a, b) => a.t - b.t);
    }
    return this;
  }

  in(t, d = 0.45) {
    this.to({ o: 1 }, t, d * 0.6);
    this.base.s = 0.7;
    return this.to({ s: 1 }, t, d, pop);
  }

  fade(t, d = 0.5) { return this.to({ o: 1 }, t, d); }

  out(t, d = 0.35) { this.gone = true; return this.to({ o: 0 }, t, d); }

  // A short shake, for refusals.
  shake(t) {
    [14, -12, 8, -5, 0].forEach((r, i) => this.to({ r }, t + i * 0.09, 0.09));
    return this;
  }

  value(k, t) {
    let v = this.base[k] ?? 0;
    for (const s of this.tracks[k] ?? []) {
      if (t < s.t) break;
      v += (s.v - v) * (t >= s.t + s.d ? 1 : s.e((t - s.t) / s.d));
    }
    return v;
  }

  seek(t) {
    const get = (k) => this.value(k, t);
    const o = get('o');
    this.g.style.display = o <= 0.001 ? 'none' : '';
    if (o <= 0.001) return;
    this.g.setAttribute('opacity', Math.min(1, o));
    this.g.setAttribute('transform', `translate(${get('x')} ${get('y')}) rotate(${get('r')}) scale(${get('s')})`);
    this.apply?.(this.g, get, t);
  }
}

const eyes = (dx, y, r) => [-dx, dx].map((x) => `<g class="eye" data-x="${x}" data-y="${y}"><circle r="${r}" fill="${C.ink}"/></g>`).join('');

function lookAndBlink(g, get, t, seed = 0) {
  const shut = (t + seed) % 3.7 < 0.13 ? 0.12 : 1;
  for (const e of g.querySelectorAll('.eye')) {
    e.setAttribute('transform', `translate(${+e.dataset.x + get('lx') * 14} ${+e.dataset.y + get('ly') * 10}) scale(1 ${shut})`);
  }
}

export class Scene {
  constructor(svg) {
    this.svg = svg;
    this.items = [];
    svg.innerHTML = `<rect width="1920" height="1080" fill="${C.ground}"/>`;
  }

  add(x, y, html, apply) { return new Item(this, x, y, html, apply); }

  seek(t) { for (const i of this.items) i.seek(t); }

  // Fade out everything still on screen, for a change of scene.
  clear(t, keep = []) {
    for (const i of this.items) if (!i.gone && !keep.includes(i)) i.out(t);
    if (!keep.includes(this.headItem)) this.headItem = null;
  }

  text(x, y, s, size = 44, { fill = C.white, anchor = 'middle', weight = 600 } = {}) {
    const lines = String(s).split('\n');
    return this.add(x, y, lines.map((l, i) => `<text x="0" y="${(i - (lines.length - 1) / 2) * size * 1.18 + size * 0.35}" font-size="${size}" font-weight="${weight}" fill="${fill}" text-anchor="${anchor}">${esc(l)}</text>`).join(''));
  }

  // The one concept label at the top of the frame. A new one replaces the last.
  head(s, t) {
    if (this.headItem) this.headItem.out(t, 0.25);
    this.headItem = this.text(960, 112, s, 72, { weight: 800 });
    this.headItem.fade(t + 0.2);
    return this.headItem;
  }

  room(x, y, w, h, label = '', { fill = C.room, ink = C.ink, size = 40 } = {}) {
    return this.add(x, y, `<rect x="${-w / 2 + 10}" y="${-h / 2 + 14}" width="${w}" height="${h}" rx="26" fill="${C.deep}"/>
      <rect x="${-w / 2}" y="${-h / 2}" width="${w}" height="${h}" rx="26" fill="${fill}"/>
      <text x="0" y="${-h / 2 + size * 1.4}" font-size="${size}" font-weight="700" fill="${ink}" text-anchor="middle">${esc(label)}</text>`);
  }

  // props: dye 0..1 (taint), evil 0..1 (hijacked), lx and ly (where it looks), zz (suspended)
  agent(x, y, r = 95) {
    const id = `dye${ids++}`;
    return this.add(x, y, `<clipPath id="${id}"><circle r="${r}"/></clipPath>
      <ellipse cx="0" cy="${r * 1.06}" rx="${r * 0.8}" ry="${r * 0.12}" fill="${C.deep}" opacity=".35"/>
      <g class="body"><circle r="${r}" fill="${C.agent}"/>
      <g clip-path="url(#${id})"><path class="dye" fill="${C.secret}"/></g>
      <g transform="scale(${r / 95})">${eyes(32, -12, 12)}
      <g class="brows" stroke="${C.ink}" stroke-width="10" stroke-linecap="round"><path d="M-54 -46 L-18 -32"/><path d="M54 -46 L18 -32"/></g>
      <path class="mouth" fill="none" stroke="${C.ink}" stroke-width="8" stroke-linecap="round"/></g></g>`, (g, get, t) => {
      const evil = get('evil');
      const sleep = get('zz');
      g.querySelector('.body').setAttribute('transform', `translate(0 ${sleep > 0.5 ? 0 : Math.sin(t * 2.2) * 4})`);
      lookAndBlink(g, get, sleep > 0.5 ? 0 : t);
      g.querySelector('.brows').setAttribute('opacity', evil);
      g.querySelector('.mouth').setAttribute('d', `M-26 ${30 + evil * 8} Q0 ${30 + 22 * (1 - 1.7 * evil) * (1 - sleep)} 26 ${30 - evil * 4}`);
      const top = r - 2 * r * 1.08 * get('dye');
      const w = Math.sin(t * 3) * 8 * (get('dye') < 0.99 ? 1 : 0);
      g.querySelector('.dye').setAttribute('d', `M${-r} ${top} Q${-r / 2} ${top - w} 0 ${top} T${r} ${top} V${r} H${-r}Z`);
    });
  }

  monitor(x, y, s = 1) {
    return this.add(x, y, `<g transform="scale(${s})"><rect x="-108" y="-100" width="232" height="216" rx="30" fill="${C.deep}"/>
      <rect x="-116" y="-112" width="232" height="216" rx="30" fill="${C.monitor}"/>${eyes(40, -40, 13)}
      <path d="M-28 -2 H28" stroke="${C.ink}" stroke-width="9" stroke-linecap="round"/>
      <path d="M-84 46 H84" stroke="${C.ink}" stroke-width="7" stroke-linecap="round"/>
      ${[-60, 0, 60].map((k) => `<g transform="translate(${k} 48) rotate(90) scale(.32)">${keyShape(C.ink)}</g>`).join('')}</g>`, (g, get, t) => lookAndBlink(g, get, t, 1.4));
  }

  supervisor(x, y, s = 1) {
    return this.add(x, y, `<g transform="scale(${s})"><path d="M8 -104 L128 104 H-112Z" fill="${C.deep}" stroke="${C.deep}" stroke-width="36" stroke-linejoin="round"/>
      <path d="M0 -116 L120 92 H-120Z" fill="${C.supervisor}" stroke="${C.supervisor}" stroke-width="36" stroke-linejoin="round"/>${eyes(30, 6, 12)}
      <path d="M-20 48 Q0 60 20 48" fill="none" stroke="${C.ink}" stroke-width="8" stroke-linecap="round"/></g>`, (g, get, t) => lookAndBlink(g, get, t, 2.3));
  }

  // label sits beneath the key; badge is a number on its ring
  key(x, y, { label = '', color = C.ink, scale = 1, badge = '', ink = C.ink } = {}) {
    return this.add(x, y, `<g transform="scale(${scale})">${keyShape(color)}${badge !== '' ? `<circle cx="-52" r="34" fill="${C.white}" stroke="${color}" stroke-width="10"/><text x="-52" y="15" font-size="42" font-weight="800" text-anchor="middle" fill="${C.ink}">${badge}</text>` : ''}</g>
      <text y="${62 * scale + 30}" font-size="36" font-weight="700" text-anchor="middle" fill="${ink}">${esc(label)}</text>`);
  }

  page(x, y, w = 200, h = 260, { secret = false, lines = 6 } = {}) {
    const col = secret ? C.secret : C.soft;
    return this.add(x, y, `<rect x="${-w / 2 + 7}" y="${-h / 2 + 9}" width="${w}" height="${h}" rx="12" fill="${C.deep}" opacity=".5"/>
      <rect x="${-w / 2}" y="${-h / 2}" width="${w}" height="${h}" rx="12" fill="${C.white}" stroke="${C.ink}" stroke-width="5"/>
      ${Array.from({ length: lines }, (_, i) => `<rect x="${-w * 0.36}" y="${-h * 0.36 + (i * h * 0.74) / lines}" width="${w * (i % 3 === 2 ? 0.45 : 0.72)}" height="${h * 0.055}" rx="5" fill="${col}"/>`).join('')}`);
  }

  envelope(x, y, { secret = false, s = 1, badge = '' } = {}) {
    return this.add(x, y, `<g transform="scale(${s})"><rect x="-75" y="-48" width="150" height="96" rx="10" fill="${secret ? C.secret : C.white}" stroke="${C.ink}" stroke-width="6"/>
      <path d="M-72 -42 L0 14 L72 -42" fill="none" stroke="${C.ink}" stroke-width="6" stroke-linejoin="round"/>
      ${badge !== '' ? `<circle cx="66" cy="44" r="28" fill="${C.white}" stroke="${C.ink}" stroke-width="6"/><text x="66" y="57" font-size="36" font-weight="800" text-anchor="middle" fill="${C.ink}">${badge}</text>` : ''}</g>`);
  }

  globe(x, y, r = 90) {
    return this.add(x, y, `<circle r="${r}" fill="${C.white}" stroke="${C.ink}" stroke-width="7"/><g fill="none" stroke="${C.ink}" stroke-width="6">
      <ellipse rx="${r * 0.45}" ry="${r}"/><path d="M${-r} 0H${r}M${-r * 0.86} ${-r * 0.5}H${r * 0.86}M${-r * 0.86} ${r * 0.5}H${r * 0.86}"/></g>`);
  }

  // A line that draws itself. prop: draw 0..1
  arrow(x1, y1, x2, y2, { color = C.white, width = 10, head = true, bend = 0 } = {}) {
    const mx = (x1 + x2) / 2 - ((y2 - y1) * bend);
    const my = (y1 + y2) / 2 + ((x2 - x1) * bend);
    const a = (Math.atan2(y2 - my, x2 - mx) * 180) / Math.PI;
    const item = this.add(0, 0, `<path class="l" d="M${x1} ${y1} Q${mx} ${my} ${x2} ${y2}" pathLength="1" stroke-dasharray="1 1" fill="none" stroke="${color}" stroke-width="${width}" stroke-linecap="round"/>
      ${head ? `<path class="h" d="M-26 -22 L4 0 L-26 22" transform="translate(${x2} ${y2}) rotate(${a})" fill="none" stroke="${color}" stroke-width="${width}" stroke-linecap="round" stroke-linejoin="round"/>` : ''}`, (g, get) => {
      g.querySelector('.l').setAttribute('stroke-dashoffset', 1 - get('draw'));
      g.querySelector('.h')?.setAttribute('opacity', get('draw') > 0.9 ? 1 : 0);
    });
    item.in = (t, d = 0.6) => item.to({ o: 1 }, t, 0.05).to({ draw: 1 }, t, d);
    return item;
  }

  cross(x, y, s = 1) {
    return this.add(x, y, `<g transform="scale(${s})"><circle r="50" fill="${C.white}" stroke="${C.ink}" stroke-width="7"/><path d="M-19 -19L19 19M19 -19L-19 19" stroke="${C.ink}" stroke-width="13" stroke-linecap="round"/></g>`);
  }

  tick(x, y, s = 1) {
    return this.add(x, y, `<g transform="scale(${s})"><circle r="50" fill="${C.monitor}" stroke="${C.ink}" stroke-width="7"/><path d="M-22 2L-6 19L23 -16" fill="none" stroke="${C.ink}" stroke-width="13" stroke-linecap="round" stroke-linejoin="round"/></g>`);
  }

  bubble(x, y, s, { w = 520, size = 42, fill = C.white, ink = C.ink, tail = 'left' } = {}) {
    const n = s.split('\n').length;
    const h = n * size * 1.18 + 50;
    const tip = tail === 'none' ? '' : 1;
    const tx = { left: -w / 2 + 70, right: w / 2 - 70, mid: 0 }[tail];
    return this.add(x, y, `${tip && `<path d="M${tx - 26} ${h / 2 - 4} L${tx} ${h / 2 + 42} L${tx + 26} ${h / 2 - 4}Z" fill="${fill}"/>`}<rect x="${-w / 2}" y="${-h / 2}" width="${w}" height="${h}" rx="28" fill="${fill}"/>
      ${s.split('\n').map((l, i) => `<text y="${(i - (n - 1) / 2) * size * 1.18 + size * 0.35}" font-size="${size}" font-weight="600" fill="${ink}" text-anchor="middle">${esc(l)}</text>`).join('')}`);
  }

  chip(x, y, s, { fill = C.white, ink = C.ink, size = 40, w } = {}) {
    const width = w ?? s.length * size * 0.54 + 60;
    return this.add(x, y, `<rect x="${-width / 2}" y="${-size * 0.9}" width="${width}" height="${size * 1.8}" rx="${size * 0.9}" fill="${fill}"/><text y="${size * 0.35}" font-size="${size}" font-weight="700" fill="${ink}" text-anchor="middle">${esc(s)}</text>`);
  }
}

function keyShape(color) {
  return `<g fill="none" stroke="${color}" stroke-width="20" stroke-linecap="round" stroke-linejoin="round"><circle cx="-52" r="32"/><path d="M-20 0H84V30M50 0V24"/></g>`;
}

// Turn an episode and its measured sentence lengths into timed beats and a scene.
export function build(svg, episode, timing) {
  const scene = new Scene(svg);
  episode.beats.forEach((beat, i) => {
    const sents = timing.beats[i].sentences;
    const b = {
      t: sents[0].start,
      end: timing.beats[i].end,
      // Time at which a phrase is spoken: its first word if words are timed, else an estimate.
      at(phrase) {
        for (const s of sents) {
          const k = s.text.indexOf(phrase);
          if (k < 0) continue;
          const mark = (s.marks ?? []).filter(([at]) => at <= k).at(-1);
          return mark ? mark[1] : s.start + (k / s.text.length) * (s.end - s.start);
        }
        throw new Error(`episode ${episode.id}, beat ${i + 1}: “${phrase}” is not in the narration`);
      },
    };
    beat.draw(scene, b);
  });
  return scene;
}
