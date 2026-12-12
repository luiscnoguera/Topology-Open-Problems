import { readFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { resolve } from 'node:path';

const MAX_IDS = 256;
const MAX_ROWS = 256;
const MAX_CELLS = 4096;
const DEFAULT_STATES = 10000;
function requireThat(ok, reason) {
  if (!ok) throw new TypeError(reason);
}
function idList(value, label) {
  requireThat(Array.isArray(value) && value.length <= MAX_IDS &&
    value.every(x => typeof x === 'string' && x.length > 0 && x.length <= 128) &&
    new Set(value).size === value.length, label + ' must be a list of distinct nonempty IDs');
  return value;
}
function intersection(sets, universe) {
  const lookup = sets.map(s => new Set(s));
  return universe.filter(x => lookup.every(s => s.has(x)));
}
function solve(constraints, points, maxStates) {
  const empty = constraints.find(c => !c.points.length);
  if (empty) return { status: 'impossible', witness: null, minimumSize: null, emptyConstraint: empty.key, states: 0 };
  // State contains exactly the constraints not yet hit. Picking an element
  // of any one of them is necessary; different pick orders share states.
  const masks = new Map(points.map(p => [p, 0n]));
  const bits = constraints.map((c, i) => {
    const bit = 1n << BigInt(i);
    for (const p of c.points) masks.set(p, masks.get(p) | bit);
    return bit;
  });
  const all = (1n << BigInt(bits.length)) - 1n;
  const order = constraints.map((_, i) => i).sort((i, j) => constraints[i].points.length - constraints[j].points.length || i - j);
  const index = new Map(points.map((p, i) => [p, i]));
  const seen = new Map([[0n, []]]);
  let states = 0;
  const LIMIT = Symbol('state limit');
  function dp(left) {
    if (seen.has(left)) return seen.get(left);
    if (states === maxStates) throw LIMIT;
    states++;
    const i = order.find(k => (bits[k] & left) !== 0n);
    let best;
    for (const p of constraints[i].points) {
      const result = [p, ...dp(left & ~masks.get(p))];
      if (best === undefined || result.length < best.length) best = result;
      if (best.length === 1) break;
    }
    seen.set(left, best);
    return best;
  }
  try {
    const witness = [...dp(all)].sort((a, b) => index.get(a) - index.get(b));
    return { status: 'optimal', witness, minimumSize: witness.length, states };
  } catch (error) {
    if (error !== LIMIT) throw error;
    // Provide a directly checked feasible witness; never impute optimality.
    const witness = new Set();
    for (const c of constraints) {
      if (!c.points.some(p => witness.has(p))) witness.add(c.points[0]);
    }
    return { status: 'budget-exhausted', witness: points.filter(p => witness.has(p)), minimumSize: null, states };
  }
}
export function auditIncidence(packet) {
  requireThat(packet?.schema === 'bridge-incidence.v1', 'Expected schema bridge-incidence.v1');
  const points = idList(packet.points, 'points');
  const known = new Set(points);
  requireThat(Array.isArray(packet.rows) && packet.rows.length > 0 && packet.rows.length <= MAX_ROWS, 'Expected 1–256 rows');
  idList(packet.rows.map(row => row?.id), 'row IDs');
  const maxStates = packet.maxStates ?? DEFAULT_STATES;
  requireThat(Number.isInteger(maxStates) && maxStates >= 0 && maxStates <= 100000, 'maxStates must be an integer between 0 and 100000');
  const hasProxy = packet.rows.some(r => r.proxy !== undefined);
  const pointList = (x, label) => {
    const list = idList(x, label);
    requireThat(list.every(p => known.has(p)), label + ' refers to an unknown point');
    return list;
  };
  let cells = 0;
  const rows = packet.rows.map(r => {
    const actual = pointList(r.actual, r.id + '.actual');
    const proxy = hasProxy ? pointList(r.proxy, r.id + '.proxy') : null;
    requireThat(proxy === null || actual.every(x => proxy.includes(x)), r.id + '.proxy must contain actual');
    const raw = r.steps ?? [];
    requireThat(Array.isArray(raw) && raw.length <= MAX_IDS, r.id + '.steps must be an array of at most 256 entries');
    cells += raw.length;
    requireThat(cells <= MAX_CELLS, 'At most 4096 steps across all rows');
    idList(raw.map(s => s?.id), r.id + ' step IDs');
    const steps = raw.map(s => ({ id: s.id, hits: pointList(s.hits, r.id + '/' + s.id) }));
    return { id: r.id, actual, proxy, steps, stepIntersection: steps.length ? intersection(steps.map(s => s.hits), points) : null };
  });
  const constraints = rows.map(r => ({ key: r.id, points: r.actual }));
  const actual = solve(constraints, points, maxStates);
  const proxy = hasProxy ? solve(rows.map(r => ({ key: r.id, points: r.proxy })), points, maxStates) : null;
  const stepRows = rows.filter(r => r.steps.length);
  const sampled = stepRows.length === rows.length ? {
    perStep: solve(rows.flatMap(r => r.steps.map(s => ({ key: [r.id,s.id], points:s.hits }))), points, maxStates),
    consistentWithinRow: solve(rows.map(r => ({ key:r.id, points:r.stepIntersection })), points, maxStates)
  } : null;
  const failures = solution => !solution?.witness ? null :
    constraints.filter(c => !c.points.some(p => solution.witness.includes(p))).map(c => c.key);
  return {
    schema: 'bridge-incidence-result.v1', scope: 'finite-input-only',
    actual, proxy, proxyWitnessMissesActual: failures(proxy),
    sampled,
    sampledWitnessMissesActual: failures(sampled?.perStep),
    consistentWitnessMissesActual: failures(sampled?.consistentWithinRow),
    rows: rows.map(r => ({
      id: r.id, proxyOnly: r.proxy?.filter(p => !r.actual.includes(p)) ?? null,
      stepIntersection: r.stepIntersection,
      firstNonNestedPair: r.steps.flatMap((s, i) => i && s.hits.some(p => !r.steps[i-1].hits.includes(p)) ? [[r.steps[i-1].id, s.id]] : [])[0] ?? null,
      sampledOnly: r.stepIntersection?.filter(p => !r.actual.includes(p)) ?? null,
      actualOutsideSamples: r.stepIntersection === null ? null : r.actual.filter(p => !r.stepIntersection.includes(p))
    }))
  };
}
if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  try {
    requireThat(process.argv.length <= 3, 'Usage: node BridgeIncidence.mjs [packet.json]');
    const path = process.argv[2];
    const input = readFileSync(path && path !== '-' ? path : 0);
    requireThat(input.length <= 4 * 1024 * 1024, 'Input exceeds 4 MiB');
    console.log(JSON.stringify(auditIncidence(JSON.parse(input.toString('utf8'))), null, 2));
  } catch (error) {
    console.error(error.message);
    process.exitCode = 1;
  }
}
