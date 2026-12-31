/**
 * What the desk may hand out while its solved list is over 5 minutes old (30 Dec 2026, app/api/desk/next). A problem closed through a
 * reduction since then leaves no row and no file of its own, and what is under it is closed with it: only the ledger puts that together, and a
 * request never builds it. So until the list is renewed: no step, and only problems that nobody has split, neither on main (its index, by path
 * range) nor in the database ("reduced" events, by index, uncached). What cannot be read is not handed out.
 */
import * as db from "@/lib/db";
import { submitStore } from "@/lib/submitenv";
import { ON_MAIN_MAX_AGE_MS } from "@/lib/deskonmain";
import { freshMainSnapshot } from "@/lib/mainindex";
import { parseStep, stepAncestors } from "@/lib/steps";
import { twinOf } from "@/lib/taken-core";

// (the index of main is believed up to ON_MAIN_MAX_AGE_MS old, as for a proof on main: a reduction merged since its last sync is not seen
// until the next one, which is the limit the desk already had for what the solved list misses; a shorter one would close the desk between syncs)
export const LATE_MS = 300_000;
const READ_MS = 1500, AGAIN_MS = 60_000, ABOVE_MAX = 12, REDUCED_MAX = 20;
/**
 * The most "events" reads one claim of a step may make (stepFresh); over it the step is not handed out. The line itself takes 2 per problem
 * above the step and 2 for the step (28 at ABOVE_MAX with a twin listing); each OTHER reduction above takes 2 per step of it (4 to 8), and
 * 2 more per step of each reduction of a split step that is followed (STEP_DEPTH_MAX). 60 is a line 8 deep with three other reductions of
 * four steps (18 + 24), or one 12 deep with four of them.
 */
export const STEP_READS_MAX = 60;
/**
 * How far down a SPLIT step of another reduction is followed to show it open (stepFresh): 0 is never (a split step is not open for sure,
 * the rule of before); 2 is the step's own steps and theirs, one more round of reads each. Below that a split step is not open for sure.
 */
export const STEP_DEPTH_MAX = 2;
// Every name a reduction file of one problem can have (lib/steps.ts REDUCTION_FILE_RE: R and one or two digits): 110 paths asked of main.
const R_NAMES = [...Array.from({ length: 10 }, (_, k) => String(k)), ...Array.from({ length: 100 }, (_, k) => String(k).padStart(2, "0"))];
// A "reduced" event as the database writes it (supabase 004 oma_register_reduction): "<problem>.R<n> into <2 to 4> steps".
const REDUCED_RE = /^(\S+\.R\d{1,2}) into ([1-4]) steps$/;

const withTwin = (id: string) => { const t = twinOf(id); return t ? [id, t] : [id]; };
// What this isolate knows: split stays split; not split is asked again after a minute (and always just before a claim: freshCheck).
const SPLIT = new Set<string>(), WHOLE = new Map<string, number>();

/** Which of these problems have a reduction on main (under the id or its twin listing); null when the index cannot tell in time. */
export async function splitOnMain(ids: string[], until: number, fresh = false): Promise<Set<string> | null> {
  const now = Date.now(), all = [...new Set(ids.flatMap(withTwin))];
  const unknown = all.filter((id) => !SPLIT.has(id) && (fresh || now - (WHOLE.get(id) ?? 0) >= AGAIN_MS));
  if (unknown.length) {
    const ms = Math.min(READ_MS, until - now), store = submitStore() as { mainSplit?: (ids: string[], now: Date, maxAgeMs: number) => Promise<string[] | null> } | null;
    if (ms <= 0 || typeof store?.mainSplit !== "function") return null;
    let timer: ReturnType<typeof setTimeout> | undefined;
    const found = await Promise.race([
      store.mainSplit(unknown, new Date(now), ON_MAIN_MAX_AGE_MS).catch(() => null),
      new Promise<null>((res) => { timer = setTimeout(() => res(null), ms); }),
    ]).finally(() => clearTimeout(timer));
    if (!found) return null;
    if (WHOLE.size > 200_000) WHOLE.clear();
    for (const id of unknown) WHOLE.set(id, now);
    for (const id of found) SPLIT.add(id);
  }
  return new Set(ids.filter((id) => withTwin(id).some((x) => SPLIT.has(x))));
}

/** The last reads before a claim: the problem (or its twin listing) settled, or split, in the database or on main. Null: not known. */
export async function freshCheck(id: string, until: number): Promise<"open" | "settled" | "split" | null> {
  // (through the namespace: a stand-in of lib/db.ts without this name still loads)
  const ask = (db as { deskAside?: <T>(fn: string, args: Record<string, unknown>, ms: number) => Promise<T> }).deskAside;
  const ms = Math.min(READ_MS, until - Date.now());
  if (!ask || ms <= 0) return null;
  const any = async (kind: string) => (await Promise.all(withTwin(id).map(async (problem) => {
    const rows = await ask<unknown>("events", { limit: 1, problem, kind }, ms);
    if (!Array.isArray(rows)) throw new Error("not a list");
    return rows.length > 0;
  }))).includes(true);
  try {
    const [settled, reduced, main] = await Promise.all([any("accepted"), any("reduced"), splitOnMain([id], until, true)]);
    return settled ? "settled" : reduced || main?.size ? "split" : main ? "open" : null;
  } catch (e) {
    console.error({ event: "desk_fresh_check", error: String(e).slice(0, 200) });
    return null;
  }
}

/** Which of these paths the index of main holds, in one read; null when the index cannot tell by `end`. */
async function onMain(paths: string[], end: number): Promise<Set<string> | null> {
  const ms = end - Date.now();
  if (ms <= 0) return null;
  let timer: ReturnType<typeof setTimeout> | undefined;
  const snap = await Promise.race([
    freshMainSnapshot(submitStore(), [...new Set(paths)], new Date(), ON_MAIN_MAX_AGE_MS).catch(() => null),
    new Promise<null>((res) => { timer = setTimeout(() => res(null), ms); }),
  ]).finally(() => clearTimeout(timer));
  return snap ? new Set(paths.filter((p) => snap.files.has(p))) : null;
}
const proofPath = (id: string) => `proofs/${id}.lean`;

/** The reductions a list of "reduced" events of `problem` names, as [reduction, steps]; false when a text cannot be read. */
function reductionsOf(problem: string, rows: { detail?: unknown }[]): [string, number][] | false {
  const out: [string, number][] = [];
  for (const e of rows) {
    const m = typeof e.detail === "string" ? REDUCED_RE.exec(e.detail) : null;
    // (a reduction of another problem than the one asked about is not one this can read)
    if (!m || parseStep(`${m[1]}.H1`)?.parent !== problem) return false;
    out.push([m[1], Number(m[2])]);
  }
  return out;
}
// The steps of each reduction (the same reduction listed twice with two counts: each count is asked for).
const stepLists = (reductions: [string, number][]) => [...new Map(reductions.map((r) => [r.join(" "), r])).values()]
  .map(([rid, n]) => Array.from({ length: n }, (_, k) => `${rid}.H${k + 1}`));

/**
 * The last reads before a STEP is claimed while the list is over 5 minutes old and under the limit of lib/desklate.ts. The list cannot
 * say what was closed since it was made, so the step is handed out ("open") only when every read answers and:
 *  - neither the step, nor any step or problem above it, nor a twin listing of one of them, has an "accepted" event: "settled";
 *  - the step itself is not split, in the database or on main: "split";
 *  - every OTHER reduction of what is above it ("reduced" events of each problem above and of its twin listing, other than the one this
 *    step stands under) is shown NOT complete: one of its steps H1 to Hn (n as the event says) is open for sure. A problem is closed
 *    through a reduction only when ALL its steps are proved, so one open step is enough; a reduction with none, or a "reduced" event
 *    whose text cannot be read: "other". Such a closing leaves no row and no file of its own: there the step waits for the list.
 * Open for sure, of a step and its twin listing: no "accepted" event (a proof, a disproof or a closing: the event does not say which) and
 * no proof in the index of main (the ledger closes a problem from what is merged, also where the database has no event of it), and
 *  - it is not split: no "reduced" event and no reduction in the index of main; or
 *  - it is split, at most STEP_DEPTH_MAX splits below the other reduction, and EVERY reduction it has is itself shown not complete in
 *    the same way (one of its steps open for sure). Every reduction it has: those its "reduced" events name (all of them readable, each
 *    count of a reduction named twice), and none on main but these: the index is asked for every name a reduction file of it can have
 *    (R_NAMES), and one that no event names (never registered: the database keeps three) cannot be listed, so the step is not open
 *    for sure. Nor is a step split on main with no event at all, or one split below STEP_DEPTH_MAX.
 * The reads go level by level, each level in one round, all its reads together. A reduction that already has its open step is not
 * followed further; where following every split step of a reduction would pass STEP_READS_MAX, only the 3, 2 or 1 with the fewest
 * steps below are followed (the others when these fail, if the reads allow). What is shown open is shown by reads that all answered,
 * so the order and the choice change how much is asked, never what "open" means.
 * Null: a read failed or ran out of time (READ_MS for all of it, every round), the line above is too long to ask about, a problem or
 * a followed step has too many reductions to list, or the reads would be more than STEP_READS_MAX. Proofs on main of the step and of
 * what is above it are the caller's read (app/api/desk/next stepsOnMain).
 * What this cannot see: a proof or reduction merged after the index of main was last made (up to ON_MAIN_MAX_AGE_MS) whose event the
 * database does not have yet, and a reduction of a problem ABOVE the step that is on main and that the database never registered (no
 * "reduced" event: as before this rule; for the split steps followed, main is asked).
 */
export async function stepFresh(id: string, until: number): Promise<"open" | "settled" | "split" | "other" | null> {
  const ask = (db as { deskAside?: <T>(fn: string, args: Record<string, unknown>, ms: number) => Promise<T> }).deskAside;
  const ms = Math.min(READ_MS, until - Date.now()), above = stepAncestors(id);
  if (!ask || ms <= 0 || !above.length || above.length > ABOVE_MAX) return null;
  const end = Date.now() + ms;
  let reads = 0;
  const events = async (problem: string, kind: string, limit: number) => {
    const left = end - Date.now();
    if (left <= 0) throw new Error("out of time");
    if (++reads > STEP_READS_MAX) throw new Error("too many reads");
    const rows = await ask<unknown>("events", { limit, problem, kind }, left);
    if (!Array.isArray(rows)) throw new Error("not a list");
    return rows as { detail?: unknown }[];
  };
  try {
    const line = [id, ...above];
    const [accepted, reduced, main, others] = await Promise.all([
      Promise.all([...new Set(line.flatMap(withTwin))].map((problem) => events(problem, "accepted", 1))),
      Promise.all(withTwin(id).map((problem) => events(problem, "reduced", 1))),
      splitOnMain([id], until, true),
      // line[i] is the step right under above[i]: its reduction is the only one that needs no proof of being incomplete.
      // For each problem above: null (not known), false (a text that cannot be read), or its other reductions as [reduction, steps].
      Promise.all(above.map(async (a, i) => {
        const own = parseStep(line[i])?.reduction, of = withTwin(a), lists = await Promise.all(of.map((problem) => events(problem, "reduced", REDUCED_MAX)));
        if (!own || lists.some((l) => l.length >= REDUCED_MAX)) return null;
        const rest: [string, number][] = [];
        for (let j = 0; j < lists.length; j++) {
          const named = reductionsOf(of[j], lists[j]);
          if (!named) return false;
          rest.push(...named.filter(([rid]) => rid !== own));
        }
        return rest;
      })),
    ]);
    if (accepted.some((rows) => rows.length)) return "settled";
    if (reduced.some((rows) => rows.length) || main?.size) return "split";
    if (!main || others.includes(null)) return null;
    if (others.includes(false)) return "other";
    const rest = stepLists((others as [string, number][][]).flat());
    if (!rest.length) return "open";

    // What is known of each step asked about: true (open for sure), false (not), or, split: `needs`, the steps of each of its reductions
    // (one of each must be open for sure), `named`, the reductions its events name, and `whole`, once main has shown no other.
    type Split = { needs: string[][]; named: Set<string>; whole: boolean };
    const seen = new Map<string, boolean | Split>();
    const sure = (step: string): boolean | undefined => {
      const v = seen.get(step);
      if (typeof v !== "object") return v;
      if (!v.needs.length) return false;
      let all: true | undefined = v.whole || undefined;
      for (const need of v.needs) {
        const each = need.map(sure);
        if (each.includes(true)) continue;
        if (each.every((x) => x === false)) return false;
        all = undefined;
      }
      return all;
    };
    const met = (need: string[]) => need.some((s) => sure(s) === true);
    // The next round: the steps not asked about yet (with how many splits they stand below the other reduction) under every reduction
    // still without its open step, and the split steps whose other reductions on main are to be asked for. Of the split steps of one
    // reduction that are still undecided, the `most` with the fewest steps below are followed (as listed, H1 first, when equal).
    const next = (most: number) => {
      const steps = new Map<string, number>(), probe = new Set<string>();
      const walk = (needs: string[][], depth: number) => {
        for (const need of needs) {
          if (met(need)) continue;
          for (const s of need) if (!seen.has(s) && !steps.has(s)) steps.set(s, depth);
          const below = (s: string) => (seen.get(s) as Split).needs.reduce((n, l) => n + l.length, 0);
          const open = need.filter((s) => typeof seen.get(s) === "object" && sure(s) === undefined).sort((x, y) => below(x) - below(y));
          for (const s of open.slice(0, most)) {
            const v = seen.get(s) as Split;
            if (!v.whole) probe.add(s);
            walk(v.needs, depth + 1);
          }
        }
      };
      walk(rest, 0);
      return { steps, probe: [...probe], asked: [...new Set([...steps.keys()].flatMap(withTwin))] };
    };
    for (;;) {
      let round: ReturnType<typeof next> | undefined;
      for (let most = 4; most > 0 && !round; most--) {
        const r = next(most);
        if (reads + 2 * r.asked.length <= STEP_READS_MAX) round = r;
      }
      if (!round) return null;
      const { steps, probe, asked } = round;
      if (!steps.size && !probe.length) break;
      // (a step at the last depth is only asked whether it is split: one row is enough)
      const limit = new Map<string, number>();
      for (const [s, depth] of steps) for (const x of withTwin(s)) limit.set(x, Math.max(limit.get(x) ?? 1, depth < STEP_DEPTH_MAX ? REDUCED_MAX : 1));
      const files = (x: string) => R_NAMES.map((r) => [`${x}.R${r}`, `reductions/${x}.R${r}.lean`]);
      const [done, cut, split, held] = await Promise.all([
        Promise.all(asked.map((problem) => events(problem, "accepted", 1))),
        Promise.all(asked.map((problem) => events(problem, "reduced", limit.get(problem)!))),
        steps.size ? splitOnMain([...steps.keys()], Math.min(until, end), true) : new Set<string>(),
        onMain([...asked.map(proofPath), ...probe.flatMap(withTwin).flatMap((x) => files(x).map((f) => f[1]))], end),
      ]);
      if (!split || !held) return null;
      const settled = new Set(asked.filter((_, i) => done[i].length)), lists = new Map(asked.map((x, i) => [x, cut[i]]));
      // (first the split steps followed in this round: a reduction on main that no event names cannot be listed)
      for (const s of probe) {
        const v = seen.get(s) as Split;
        if (withTwin(s).some((x) => files(x).some(([rid, path]) => held.has(path) && !v.named.has(rid)))) seen.set(s, false);
        else v.whole = true;
      }
      for (const [s, depth] of steps) {
        const of = withTwin(s), rows = of.map((x) => lists.get(x)!);
        if (of.some((x) => settled.has(x) || held.has(proofPath(x)))) seen.set(s, false);
        // (split on main with no event: its steps cannot be listed)
        else if (!rows.some((l) => l.length)) seen.set(s, !split.has(s));
        else if (depth >= STEP_DEPTH_MAX) seen.set(s, false);
        else if (rows.some((l) => l.length >= REDUCED_MAX)) return null;
        else {
          const named = of.map((x, j) => reductionsOf(x, rows[j]));
          if (named.includes(false)) seen.set(s, false);
          else {
            const all = (named as [string, number][][]).flat();
            seen.set(s, { needs: stepLists(all), named: new Set(all.map(([rid]) => rid)), whole: false });
          }
        }
      }
    }
    return rest.every(met) ? "open" : "other";
  } catch (e) {
    console.error({ event: "desk_step_fresh", error: String(e).slice(0, 200) });
    return null;
  }
}
