import { C } from '../engine.js';

const TITLES = ['Why agents need a sandbox', 'Keys, not trust', 'The keeper of the keys', 'You cannot unread a secret', 'Taking a key back', 'How do we know?'];
const ORDINAL = ['one', 'two', 'three', 'four', 'five', 'six'];

export const title = (n) => TITLES[n - 1];

// Opening beat: the agent beside the title.
export const opening = (n) => ({
  say: `Part ${ORDINAL[n - 1]}. ${TITLES[n - 1].replace(/\?$/, '')}${TITLES[n - 1].endsWith('?') ? '?' : '.'}`,
  draw(S, b) {
    S.room(480, 540, 560, 560).to({ o: 1 }, 0, 0.01);
    // Each part's card shows its own subject.
    const hero = n === 3 ? S.monitor(480, 545, 1.5) : S.agent(480, [2, 5].includes(n) ? 610 : 545, [2, 5].includes(n) ? 145 : 175);
    hero.to({ o: 1 }, 0, 0.01).to({ lx: 1 }, 0.5);
    if (n === 1) hero.to({ evil: 1 }, 1.4);
    if (n === 2) S.key(480, 365, { scale: 0.95 }).to({ o: 1 }, 0, 0.01);
    if (n === 4) hero.to({ dye: 1 }, 0.4, 2);
    if (n === 5) S.key(480, 365, { scale: 0.95 }).to({ o: 1 }, 0, 0.01).shake(1).out(1.6);
    if (n === 6) S.tick(690, 330, 1.3).in(1);
    const words = TITLES[n - 1].split(' ');
    const lines = [''];
    for (const w of words) {
      if (lines.at(-1) && `${lines.at(-1)} ${w}`.length > 15) lines.push('');
      lines[lines.length - 1] = `${lines.at(-1)} ${w}`.trim();
    }
    S.text(860, 500, lines.join('\n'), 124, { anchor: 'start', weight: 800 }).to({ o: 1 }, 0, 0.01);
    S.text(864, 270, `Agentic seL4 primer, part ${n} of 6`, 42, { anchor: 'start', fill: C.monitor }).to({ o: 1 }, 0, 0.01);
    S.text(864, 790, 'An unofficial personal project,\nnot the Agentic-seL4 research project itself', 36, { anchor: 'start', fill: C.soft, weight: 500 }).to({ o: 1 }, 0, 0.01);
    S.clear(b.end - 0.35);
  },
});

// Closing card, added to the last beat of an episode.
export function closing(S, t, n) {
  S.clear(t);
  const last = n === 6;
  S.text(960, 470, last ? 'Read the code and the proofs' : `Next: ${TITLES[n]}`, 96, { weight: 800 }).fade(t + 0.35);
  S.text(960, 610, 'github.com/Joe-Heffer/agentic-seL4', 46, { fill: C.monitor }).fade(t + 0.35);
}
