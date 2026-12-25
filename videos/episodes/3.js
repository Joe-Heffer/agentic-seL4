import { C } from '../engine.js';
import { closing, opening, title } from './common.js';

let agentRoom, agent, mon, sup;

export default {
  id: 3, slug: 'the-keeper-of-the-keys', title: title(3),
  beats: [
    opening(3),
    {
      say: 'What an agent needs changes as it works. It may need a file for one step, and should lose it before the next.',
      draw(S, b) {
        S.head('Needs change', b.t + 0.3);
        agentRoom = S.room(960, 560, 560, 520, 'Agent').in(b.t);
        agent = S.agent(960, 610, 115).in(b.t + 0.1);
        const f = S.page(400, 560, 220, 280).in(b.at('a file'));
        const k = S.key(960, 420, { scale: 0.75 }).in(b.at('a file') + 0.2);
        const a = S.arrow(660, 560, 535, 560, { color: C.agent, width: 14 }).in(b.at('for one'));
        agent.to({ y: 655, lx: -1 }, b.at('a file'));
        [k, a].forEach((i) => i.out(b.at('lose it')));
        agent.to({ lx: 0 }, b.at('before'));
        f.out(b.end);
      },
    },
    {
      say: 'Common seL4 toolkits fix who can reach what when the system is built. This repository designs a small program that can change it while the agent runs. It is called the capability monitor.',
      draw(S, b) {
        const locked = S.chip(960, 230, 'Fixed when built', { size: 46 }).in(b.at('fix who'));
        locked.out(b.at('This repository'));
        agentRoom.to({ x: 1480 }, b.at('This repository')); agent.to({ x: 1480, y: 640 }, b.at('This repository'));
        mon = S.monitor(860, 540, 1.35).in(b.at('a small'));
        S.head('The capability monitor', b.at('called'));
        agent.to({ lx: -1 }, b.at('a small'));
      },
    },
    {
      say: 'The monitor keeps the original of every key the agent is given. A second program, the supervisor, looks at the task and asks the monitor for changes.',
      draw(S, b) {
        S.key(860, 790, { color: C.white, label: 'original', ink: C.white, scale: 0.9 }).in(b.at('original'));
        const given = S.key(860, 540, { scale: 0.75 });
        given.fade(b.at('the agent is given'), 0.1).to({ x: 1480, y: 430 }, b.at('the agent is given') + 0.1, 0.8);
        sup = S.supervisor(330, 550, 1.25).in(b.at('A second'));
        S.text(330, 760, 'Supervisor', 46).fade(b.at('the supervisor'));
        S.text(860, 335, 'Monitor', 46).fade(b.at('the supervisor'));
        mon.to({ lx: -1 }, b.at('asks'));
        S.arrow(520, 550, 670, 550, { width: 14 }).in(b.at('asks'));
        sup.to({ lx: 1 }, b.at('asks'));
      },
    },
    {
      say: 'There are six requests. Grant shares some memory or a file store. Mint gives a key to a tool. Narrow removes some of a key’s rights. Revoke takes the key away. Taint marks the agent as having seen something confidential. And declassify opens a guarded way out.',
      draw(S, b) {
        S.clear(b.t);
        S.head('Six requests', b.t + 0.2);
        const ops = [['grant', 'share memory or files', 'Grant'], ['mint', 'give a key to a tool', 'Mint'], ['narrow', 'remove some rights', 'Narrow'],
          ['revoke', 'take a key away', 'Revoke'], ['taint', 'mark: has seen a secret', 'Taint'], ['declassify', 'open a guarded way out', 'And declassify']];
        ops.forEach(([op, what, cue], i) => {
          const x = 400 + (i % 3) * 560;
          const y = 390 + Math.floor(i / 3) * 340;
          const t = b.at(cue);
          const fill = op === 'taint' ? C.secret : C.room;
          const ink = op === 'taint' ? C.white : C.ink;
          S.room(x, y, 510, 280, '', { fill }).in(t);
          S.text(x, y - 35, op, 76, { fill: ink, weight: 800 }).in(t);
          S.text(x, y + 60, what, 40, { fill: ink, weight: 500 }).in(t);
        });
      },
    },
    {
      say: 'The agent might fool the supervisor. So the monitor does not trust the supervisor either. A request that would break the rules is refused, whoever asks.',
      draw(S, b) {
        S.clear(b.t);
        const a = S.agent(330, 560, 130).in(b.t + 0.2);
        a.to({ evil: 1, lx: 1 }, b.at('fool'));
        const s = S.supervisor(900, 560, 1.3).in(b.t + 0.3);
        S.arrow(490, 560, 715, 560, { color: C.secret, width: 14 }).in(b.at('fool'));
        const m = S.monitor(1540, 540, 1.4).in(b.at('the monitor'));
        s.to({ lx: 1 }, b.at('A request'));
        S.arrow(1095, 560, 1345, 560, { width: 14 }).in(b.at('A request'));
        S.bubble(1540, 290, 'No.', { w: 220, size: 60, tail: 'mid' }).in(b.at('is refused'));
        m.to({ lx: -1 }, b.at('A request')).shake(b.at('is refused'));
        S.head('Refused, whoever asks', b.at('is refused'));
        S.text(330, 760, 'Agent', 46).fade(b.t + 0.3);
        S.text(900, 760, 'Supervisor', 46).fade(b.t + 0.3);
        S.text(1540, 760, 'Monitor', 46).fade(b.at('the monitor'));
      },
    },
    {
      say: 'That keeps the trusted part small. It is the kernel, the monitor, and a few simple tool programs. The agent and its supervisor are outside it. The monitor’s next job is to keep track of secrets.',
      draw(S, b) {
        S.clear(b.t);
        S.head('What must be trusted', b.t + 0.2);
        S.room(1310, 560, 900, 640, 'Trusted', { fill: C.deep, ink: C.monitor, size: 52 }).in(b.t + 0.2);
        S.room(1310, 780, 780, 130, 'seL4 kernel', { fill: C.monitor, size: 50 }).in(b.at('the kernel'));
        S.monitor(1110, 550, 1.1).in(b.at('the monitor'));
        S.room(1510, 550, 340, 240, 'Tools', { size: 48 }).in(b.at('a few simple'));
        S.envelope(1510, 580, { s: 0.9 }).in(b.at('a few simple') + 0.1);
        S.agent(390, 400, 105).in(b.at('The agent')).to({ evil: 1 }, b.at('The agent') + 0.3);
        S.supervisor(390, 740, 0.95).in(b.at('its supervisor'));
        closing(S, b.end + 0.1, 3);
      },
    },
  ],
};
