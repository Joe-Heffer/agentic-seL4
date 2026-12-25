import { C } from '../engine.js';
import { closing, opening, title } from './common.js';

let kernel, agentRoom, agent, mailRoom, fileRoom, mail, file, fileKey, readTag;

export default {
  id: 2, slug: 'keys-not-trust', title: title(2),
  beats: [
    opening(2),
    {
      say: 'seL4 is a microkernel, a very small operating system core. Files, networking and tools all run outside it, as separate programs.',
      draw(S, b) {
        S.head('A microkernel', b.t + 0.3);
        kernel = S.room(960, 880, 1500, 130, 'seL4', { fill: C.monitor, size: 60 }).in(b.t);
        fileRoom = S.room(400, 510, 400, 480, 'Files').in(b.at('Files'));
        agentRoom = S.room(960, 510, 520, 480, 'Agent').in(b.at('as separate'));
        mailRoom = S.room(1520, 510, 400, 480, 'Email').in(b.at('tools'));
        file = S.page(400, 550, 180, 230).in(b.at('Files') + 0.2);
        mail = S.envelope(1520, 550, { s: 1.5 }).in(b.at('tools') + 0.2);
        agent = S.agent(960, 550, 105).in(b.at('as separate') + 0.2);
      },
    },
    {
      say: 'Each program lives in its own sealed room, called a protection domain. By default, it can reach nothing outside.',
      draw(S, b) {
        S.head('Protection domains', b.at('called'));
        agent.to({ lx: -1 }, b.at('By default')).to({ lx: 1 }, b.at('nothing'));
        const l = S.cross(650, 510, 0.9).in(b.at('nothing'));
        const r = S.cross(1270, 510, 0.9).in(b.at('nothing'));
        l.out(b.end); r.out(b.end);
      },
    },
    {
      say: 'To use something, a program needs a capability. Think of it as a key. It opens one door, and it says what you may do there. Read, write, or call.',
      draw(S, b) {
        S.head('Capabilities', b.at('capability'));
        fileKey = S.key(960, 385, { scale: 0.7 }).in(b.at('key'));
        agent.to({ y: 545, lx: 0, ly: -1 }, b.at('key'));
        const a = S.arrow(840, 380, 520, 480, { color: C.agent, width: 14 }).in(b.at('opens one'));
        ['read', 'write', 'call'].forEach((w, i) => {
          const c = S.chip(800 + i * 160, 703, w, { fill: C.ink, ink: C.white, size: 36, w: 145 }).in(b.at(['Read', 'write', 'or call'][i]));
          if (w !== 'read') c.out(b.end); else readTag = c;
        });
        readTag.to({ x: 960 }, b.end);
        a.out(b.end);
      },
    },
    {
      say: 'A program cannot make its own keys, or guess one. If the agent holds no key to the email tool, it cannot send email. It does not matter how persuasive the web page was.',
      draw(S, b) {
        agent.to({ evil: 1, lx: 1, ly: 0 }, b.at('If the agent'));
        S.arrow(1100, 545, 1290, 545, { color: C.secret, width: 14 }).in(b.at('cannot send'));
        S.cross(1290, 545, 1.2).in(b.at('cannot send') + 0.4).shake(b.at('cannot send') + 0.8);
        S.head('No key, no access', b.at('cannot send'));
      },
    },
    {
      say: 'Keys have a family tree. When one key is made from another, the kernel remembers. Take back the parent, and every key made from it goes too.',
      draw(S, b) {
        S.clear(b.t, [kernel]);
        S.head('Every key has a parent', b.t + 0.2);
        const opt = { color: C.white, scale: 0.95 };
        S.key(960, 280, opt).in(b.t + 0.2);
        const mid = S.key(1300, 500, opt).in(b.at('made from another'));
        const l1 = S.arrow(1010, 345, 1240, 440, { head: false }).in(b.at('made from another'));
        S.key(620, 500, opt).in(b.at('made from another') + 0.2);
        S.arrow(910, 345, 680, 440, { head: false }).in(b.at('made from another') + 0.2);
        const kids = [1130, 1470].flatMap((x, i) => [
          S.arrow(1300 + (i ? 45 : -45), 560, x, 660, { head: false }).in(b.at('the kernel') + i * 0.2),
          S.key(x, 720, opt).in(b.at('the kernel') + i * 0.2),
        ]);
        mid.shake(b.at('Take back'));
        [mid, l1].forEach((i) => i.out(b.at('the parent') + 0.2));
        kids.forEach((i) => i.out(b.at('every key')));
      },
    },
    {
      say: 'seL4 is unusual in another way. For some processors, there are mathematical proofs that its code does what its specification says.',
      draw(S, b) {
        S.clear(b.t, [kernel]);
        S.head('A kernel with proofs', b.t + 0.4);
        S.room(560, 520, 520, 380, 'Specification', { size: 48 }).in(b.t + 1.2);
        S.room(1360, 520, 520, 380, 'Code', { size: 48 }).in(b.t + 1.4);
        S.text(560, 555, 'What it\nshould do', 56, { fill: C.ink }).in(b.at('specification') + 0.1);
        S.text(1360, 555, 'What it\ndoes', 56, { fill: C.ink }).in(b.at('its code') + 0.1);
        S.arrow(1070, 520, 850, 520, { width: 14 }).in(b.at('does what'));
        S.tick(960, 420).in(b.at('says'));
      },
    },
    {
      say: 'That gives solid ground to build on. But an agent’s permissions have to change while it works, and that needs one more piece.',
      draw(S, b) {
        S.clear(b.at('But'), [kernel]);
        const a = S.agent(960, 580, 150).in(b.at('But') + 0.3);
        S.head('Permissions that change', b.at('permissions'));
        [[560, 420], [1360, 420], [560, 680], [1360, 680]].forEach(([x, y], i) => {
          const k = S.key(x, y, { color: C.white, scale: 1.1 }).in(b.at('permissions') + i * 0.25);
          if (i % 2) k.out(b.at('while') + i * 0.2);
        });
        a.to({ lx: 1 }, b.at('permissions')).to({ lx: -1 }, b.at('while'));
        closing(S, b.end + 0.1, 2);
      },
    },
  ],
};
