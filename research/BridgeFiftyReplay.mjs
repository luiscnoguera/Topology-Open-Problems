import { readFileSync } from 'node:fs';
import { scopes,cards } from './BridgeFiftyScopes.mjs';
import { runRegister } from './BridgeScopedIntake.mjs';
if (!process.argv[2]) throw Error('Usage: node research/BridgeFiftyReplay.mjs <frozen-register.json> [legacy-traces.json]');
const read = path => JSON.parse(readFileSync(path,'utf8'));
const rows = read(process.argv[2]);
if (rows.length !== 50) throw Error('Expected the same fifty rows as the baseline');
const traces = runRegister(rows,scopes,cards);
const tested=traces.filter(t=>t.state==='scoped-search');
const bridged = tested.filter(t=>t.cases.some(c=>c.candidates.length>0));
const baseline = process.argv[3] && read(process.argv[3]);
if (baseline && JSON.stringify(baseline.map(x=>[x.id,x.statement])) !== JSON.stringify(rows.map(x=>[x.id,x.statement]))) {
  throw Error('Baseline and upgraded statements are not identical');
}
const summary = {
  rows:traces.length,
  legacyReaderStates:baseline ? Object.fromEntries(['abstain','blocked','proposed'].map(s=>[s,baseline.filter(x=>x.reader.state===s).length])) : null,
  legacyHandScoped:baseline ? baseline.filter(x=>Array.isArray(x.typed.forward)).length : null,
  reviewedIntake:tested.length,
  unsupported:traces.length-tested.length,
  candidatesWithRoutes:bridged.length,
  searchCases:tested.reduce((n,t)=>n+t.cases.length,0),
  casesWithUnprovedPremises:tested.flatMap(t=>t.cases).filter(c=>c.state==='open-premises').length,
  replayedLeanProofs:0,
  scope:'frozen, manually translated diagnostic replay; not a blind text-to-proof benchmark'
};
console.log(JSON.stringify({summary,traces},null,2));
