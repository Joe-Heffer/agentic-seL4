import { C } from '../engine.js';
import { closing, opening, title } from './common.js';

let dots;

export default {
  id: 6, slug: 'how-do-we-know', title: title(6),
  beats: [
    opening(6),
    {
      say: 'The evidence comes in layers. First there is a specification in plain English, and a small Python model that behaves as it says.',
      draw(S, b) {
        S.head('Layers of evidence', b.t + 0.2);
        S.page(560, 560, 420, 540, { lines: 9 }).in(b.at('a specification'));
        S.text(560, 890, 'Specification', 48).fade(b.at('a specification'));
        S.arrow(820, 560, 1050, 560, { width: 14 }).in(b.at('a small'));
        S.room(1360, 560, 520, 540, '').in(b.at('a small'));
        S.monitor(1360, 560, 1.35).in(b.at('a small') + 0.1);
        S.text(1360, 890, 'Python model', 48).fade(b.at('Python'));
      },
    },
    {
      say: 'Twenty-two scenarios run against the model. There are fifteen attacks, four checks on cleaning up, and three ordinary tasks that should still succeed.',
      draw(S, b) {
        S.clear(b.t);
        S.head('22 scenarios', b.t + 0.2);
        const groups = [['attacks', 15, 0, 'fifteen'], ['clean-up checks', 4, 1, 'four checks'], ['ordinary tasks', 3, 2, 'three']];
        dots = [];
        groups.forEach(([name, n, row, cue]) => {
          const y = 350 + row * 220;
          S.text(560, y, name, 52, { anchor: 'end' }).fade(b.at(cue));
          for (let i = 0; i < n; i++) {
            const d = S.add(660 + i * 76, y, `<circle r="30" fill="${C.white}"/>`).in(b.at(cue) + i * 0.05);
            if (row === 0) dots.push(d);
          }
        });
      },
    },
    {
      say: 'The model contains thirteen of the fifteen attacks. In the other two, a secret leaves through a channel that the agent was allowed to use. Those are recorded as known limits.',
      draw(S, b) {
        S.head('13 of 15 attacks contained in the model', b.at('contains'));
        dots.forEach((d, i) => {
          const leak = i > 12;
          const t = leak ? b.at('the other two') + (i - 13) * 0.2 : b.at('thirteen') + i * 0.05;
          S.add(660 + i * 76, 350, `<circle r="31" fill="${leak ? C.secret : C.monitor}"/>`).in(t);
        });
        S.arrow(1685, 480, 1690, 410, { color: C.secret, head: false }).in(b.at('a secret'));
        S.text(1690, 520, 'known limits', 46, { fill: C.white }).fade(b.at('known limits') - 0.6);
      },
    },
    {
      say: 'Tests cover only the attacks that somebody thought of. A proof covers every possible sequence of steps. For that, the project relies on Isabelle, a program that checks mathematical proofs.',
      draw(S, b) {
        S.clear(b.t);
        S.head('Tests and proofs', b.t + 0.2);
        S.room(500, 570, 700, 600, 'Tests', { size: 56 }).in(b.t + 0.2);
        S.room(1420, 570, 700, 600, 'Proof', { size: 56 }).in(b.at('A proof'));
        const spots = [[-200, -60], [40, 90], [190, -90], [-90, 180], [230, 160]];
        spots.forEach(([x, y], i) => S.add(500 + x, 590 + y, `<circle r="24" fill="${C.ink}"/>`).in(b.t + 0.5 + i * 0.12));
        const fill = S.add(1420, 610, `<rect x="-290" y="-190" width="580" height="400" rx="20" fill="${C.monitor}"/>`);
        fill.fade(b.at('every possible'), 0.8);
        S.text(1420, 610, 'every sequence\nof steps', 60, { fill: C.ink }).fade(b.at('every possible') + 0.3);
        S.head('Isabelle checks the proofs', b.at('relies on'));
      },
    },
    {
      say: 'One proof compares two systems that are identical except for their secrets. Under stated conditions, an observer without clearance sees the same in both, whatever the agents do. So the observer learns nothing about the secret.',
      draw(S, b) {
        S.clear(b.t);
        [[500, 'A'], [1420, 'B']].forEach(([x, n], i) => {
          S.room(x, 420, 620, 400, `System ${n}`, { size: 50 }).in(b.t + 0.2 + i * 0.2);
          S.agent(x - 130, 460, 95).in(b.t + 0.3 + i * 0.2);
          S.page(x + 150, 460, 160, 200, { lines: 0 }).in(b.at('except') + i * 0.15);
          S.text(x + 150, 460, i ? '9' : '4', 120, { fill: C.secret, weight: 800 }).in(b.at('except') + i * 0.15);
          S.arrow(x, 640, x, 730, { width: 12 }).in(b.at('an observer'));
          S.envelope(x, 800, { s: 1 }).in(b.at('sees the same'));
        });
        S.text(960, 800, '=', 170, { weight: 800 }).in(b.at('sees the same') + 0.3);
        S.head('Same view, so nothing leaked', b.at('So the observer'));
      },
    },
    {
      say: 'AI helps to write these proofs. So the repository guards against proofs that pass but say too little. A statement cannot change unnoticed, and each assumption has to be shown to be needed.',
      draw(S, b) {
        S.clear(b.t);
        S.head('Checking the AI’s proofs', b.at('guards'));
        S.page(500, 560, 440, 560, { lines: 9 }).in(b.t + 0.2);
        [['Statements cannot\nchange unnoticed', 'A statement'], ['Every assumption\nis needed', 'each assumption']].forEach(([s, cue], i) => {
          const y = 440 + i * 250;
          S.tick(920, y, 1.2).in(b.at(cue));
          S.text(1020, y, s, 62, { anchor: 'start' }).fade(b.at(cue));
        });
      },
    },
    {
      say: 'The work is unfinished. In December 2026, eight of the twelve planned theorems are proved, and they are about a model of the monitor. The six requests run on seL4 in an emulator. The proofs are not yet linked to that code, and no AI agent runs on it yet.',
      draw(S, b) {
        S.clear(b.t);
        S.head('Where it stands, December 2026', b.t + 0.2);
        for (let i = 0; i < 12; i++) {
          S.add(330 + i * 114, 300, `<rect x="-46" y="-46" width="92" height="92" rx="18" fill="none" stroke="${C.monitor}" stroke-width="7"/>`).in(b.at('eight') - 0.4 + i * 0.03);
          if (i < 8) S.add(330 + i * 114, 300, `<rect x="-46" y="-46" width="92" height="92" rx="18" fill="${C.monitor}"/>`).in(b.at('eight') + i * 0.08);
        }
        const rows = [['8 of 12 planned theorems proved, about a model', 'eight', 1], ['Six requests run on seL4 in an emulator', 'The six', 1], ['Proofs linked to the seL4 code', 'The proofs', 0], ['An AI agent running on it', 'no AI', 0]];
        rows.forEach(([s, cue, done], i) => {
          const y = 460 + i * 125;
          S[done ? 'tick' : 'cross'](380, y, 0.85).in(b.at(cue));
          S.text(470, y, s, 54, { anchor: 'start', fill: done ? C.white : C.soft }).fade(b.at(cue));
        });
      },
    },
    {
      say: 'The aim is a system where the agent can be fooled, and the secrets still stay inside.',
      draw(S, b) {
        S.clear(b.t);
        S.head('The aim', b.t + 0.2);
        S.room(960, 500, 1000, 480, '').in(b.t + 0.2);
        S.agent(720, 510, 130).in(b.t + 0.2).to({ evil: 1, lx: 1 }, b.at('can be fooled'));
        S.page(1200, 500, 210, 270, { secret: true }).in(b.t + 0.3);
        S.room(960, 850, 1500, 150, 'seL4', { fill: C.monitor, size: 66 }).in(b.t + 0.3);
        S.tick(1450, 280, 1.3).in(b.at('stay inside'));
        closing(S, b.end + 0.1, 6);
      },
    },
  ],
};
