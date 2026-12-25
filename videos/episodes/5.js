import { C } from '../engine.js';
import { closing, opening, title } from './common.js';

let agentRoom, agent, note, queued, call;

export default {
  id: 5, slug: 'taking-a-key-back', title: title(5),
  beats: [
    opening(5),
    {
      say: 'Taking back a key sounds simple. The kernel can do it in one call. But that call removes the key, and nothing else.',
      draw(S, b) {
        agentRoom = S.room(960, 500, 480, 520, 'Agent').in(b.t);
        agent = S.agent(960, 600, 110).in(b.t + 0.1);
        const key = S.key(960, 400, { scale: 0.75 }).in(b.t + 0.3);
        S.head('Revoke', b.at('The kernel'));
        key.shake(b.at('removes')).out(b.at('the key, and'));
        agent.to({ ly: -1 }, b.at('removes')).to({ ly: 0 }, b.end);
      },
    },
    {
      say: 'Look at what the agent was in the middle of. It has left a note in some shared memory. It has a message waiting in a tool’s queue. And it has a request that the tool has only half finished.',
      draw(S, b) {
        S.head('What gets left behind', b.t);
        [agentRoom, agent].forEach((i) => i.to({ x: 420 }, b.t));
        S.room(960, 430, 400, 140, '', { fill: C.deep }).in(b.at('a message') - 0.4);
        S.room(1500, 500, 480, 520, 'Tool').in(b.t + 0.3);
        S.room(960, 760, 420, 230, 'Shared memory').in(b.at('shared memory') - 0.5);
        note = S.page(960, 795, 110, 120, { secret: true, lines: 4 }).in(b.at('shared memory'));
        queued = S.envelope(1070, 430, { s: 0.95 }).in(b.at('a message'));
        S.text(960, 315, 'Queue', 42).fade(b.at('queue'));
        const spin = S.add(1500, 540, `<circle r="80" fill="none" stroke="${C.soft}" stroke-width="22"/><circle class="a" r="80" fill="none" stroke="${C.ink}" stroke-width="22" pathLength="1" stroke-dasharray=".5 1" stroke-linecap="round"/>`, (g, get, t) => g.querySelector('.a').setAttribute('transform', `rotate(${(t * 90 * (1 - get('stop'))) % 360})`));
        call = spin.in(b.at('half finished'));
      },
    },
    {
      say: 'All three outlive the key. The next user of that memory could read the note. The tool could still act on the message.',
      draw(S, b) {
        [note, queued, call].forEach((i) => i.shake(b.at('All three') + 0.2));
        note.to({ s: 1.35 }, b.at('could read')).to({ s: 1 }, b.at('The tool'));
        queued.to({ s: 1.35 }, b.at('act on')).to({ s: 1 }, b.end);
      },
    },
    {
      say: 'So the monitor follows a routine. Suspend the agent, if a tool has to help clean up. Remove the key. Wipe the shared memory. Drain the waiting messages. Abort the unfinished request. Then resume the agent.',
      draw(S, b) {
        S.head('Six steps', b.t);
        const key2 = S.key(420, 400, { scale: 0.75 }).in(b.t);
        [['suspend', 'Suspend'], ['remove', 'Remove'], ['wipe', 'Wipe'], ['drain', 'Drain'], ['abort', 'Abort'], ['resume', 'Then resume']].forEach(([w, cue], i) => {
          const x = 335 + i * 250;
          S.chip(x, 950, w, { w: 230, size: 42 }).in(b.t + 0.2 + i * 0.08);
          S.chip(x, 950, w, { w: 230, size: 42, fill: C.agent }).fade(b.at(cue), 0.2);
        });
        agent.to({ zz: 1 }, b.at('Suspend'), 0.3);
        agentRoom.to({ o: 0.55 }, b.at('Suspend'));
        key2.shake(b.at('Remove')).out(b.at('Remove') + 0.5);
        note.to({ s: 0, o: 0 }, b.at('Wipe') + 0.2);
        queued.to({ y: 250, o: 0 }, b.at('Drain') + 0.2);
        call.to({ stop: 1 }, b.at('Abort'), 0.2).to({ s: 0, o: 0 }, b.at('Abort') + 0.4);
        agent.to({ zz: 0 }, b.at('Then resume'), 0.3);
        agentRoom.to({ o: 1 }, b.at('Then resume'));
      },
    },
    {
      say: 'How does the tool know which messages to drop? Every key to a tool carries a badge, a number that the agent cannot change. The tool drops everything with that number.',
      draw(S, b) {
        S.clear(b.t);
        S.head('Badges', b.at('a badge'));
        S.room(1380, 560, 760, 560, 'Tool').in(b.t + 0.2);
        S.agent(400, 420, 90).in(b.t + 0.3);
        S.agent(400, 760, 90).in(b.t + 0.4);
        S.key(660, 420, { badge: 7, scale: 1.1, color: C.white }).in(b.at('a badge'));
        S.key(660, 760, { badge: 8, scale: 1.1, color: C.white }).in(b.at('a badge') + 0.2);
        [[1160, 7], [1380, 8], [1600, 7]].forEach(([x, n], i) => {
          const e = S.envelope(x, 580, { s: 1.15, badge: n }).in(b.t + 0.5 + i * 0.15);
          if (n === 7) e.shake(b.at('The tool drops')).to({ y: 760, o: 0 }, b.at('everything'));
        });
      },
    },
    {
      say: 'If any step fails, the agent stays suspended. A stopped agent is a nuisance. An agent running in an unknown state is a risk.',
      draw(S, b) {
        S.clear(b.t);
        S.head('If in doubt, stay stopped', b.at('stays'));
        S.room(960, 560, 640, 580, 'Agent').in(b.t + 0.2);
        S.agent(960, 560, 140).in(b.t + 0.2).to({ zz: 1 }, b.at('stays'), 0.3);
        S.chip(960, 780, 'suspended', { size: 48, fill: C.ink, ink: C.white }).in(b.at('suspended'));
      },
    },
    {
      say: 'When every step succeeds, the agent carries on with the permissions it has left. Nothing lingers from the ones it lost.',
      draw(S, b) {
        S.clear(b.t);
        S.head('Carry on, with less', b.at('carries on'));
        S.room(960, 560, 640, 580, 'Agent').in(b.t + 0.2);
        const a = S.agent(960, 680, 125).in(b.t + 0.2);
        S.key(840, 440, { scale: 0.7 }).in(b.at('permissions'));
        const lost = S.key(1080, 440, { scale: 0.7 });
        lost.to({ o: 0.12 }, b.at('Nothing'));
        a.to({ lx: -0.5, ly: -1 }, b.at('permissions'));
        closing(S, b.end + 0.1, 5);
      },
    },
  ],
};
