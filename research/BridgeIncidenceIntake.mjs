import { readFileSync } from 'node:fs';
import { auditIncidence } from './BridgeIncidence.mjs';

const checkpoints = {
  P92: {
    file: 'P92',
    source: 'https://github.com/luiscnoguera/Topology-Open-Problems/blob/8188fbc8566b8e5951fa469341b4036f9acb3d11/research/P92-sharp-incidence.md',
    next: 'On the same map and fiber, find one finite set meeting all actual lift-limit sets. Do not substitute closures or finite-rank samples for actual incidence.'
  },
  m460: {
    file: 'M460',
    source: 'https://github.com/luiscnoguera/Topology-Open-Problems/blob/84a8ec212de1faa0018f9039da3f214156549f76/research/M460StoneRecovery.md',
    next: 'In each countable block, require the same label to satisfy every observation in a given finite conjunction of whole-carrier containment and pseudoneighborhood tests.'
  }
};
const cache = new Map();
// Reviewed controls are replayed here, not loaded from saved result output.
export function incidenceGuidance(id) {
  if (!Object.hasOwn(checkpoints,id)) return null;
  if (!cache.has(id)) {
    const {file,source,next} = checkpoints[id];
    const input = new URL('./BridgeIncidenceExamples/'+file+'.json', import.meta.url);
    const r = auditIncidence(JSON.parse(readFileSync(input,'utf8')));
    cache.set(id,{
      state:'finite-control-only', pattern:id, source, next,
      control:{
        fixture:'research/BridgeIncidenceExamples/'+file+'.json',
        actual:{status:r.actual.status, minimumSize:r.actual.minimumSize},
        proxy:r.proxy && {status:r.proxy.status, minimumSize:r.proxy.minimumSize, missesActual:r.proxyWitnessMissesActual},
        eachSample:r.sampled?.perStep.status ?? null,
        sameWitnessInRow:r.sampled?.consistentWithinRow.status ?? null,
        sampledWitnessMissesActual:r.sampledWitnessMissesActual
      }
    });
  }
  return structuredClone(cache.get(id));
}

export function matchP92(cases, searched) {
  return cases.some(({goal,premises,direction},i)=>{
    if(direction!=='forward' || goal.pred!=='weakFirstCountable' ||
       ['inconsistent','search-limit'].includes(searched[i].state)) return false;
    const [y]=goal.args;
    return premises.some(p=>{
      if(p.negative||p.pred!=='openClosedSurjection') return false;
      const [f,x,target]=p.args;
      if(target!==y||x===y) return false;
      return premises.some(a=>!a.negative&&a.repr==='weakFirstCountable('+x+')') &&
        !premises.some(a=>a.negative && ['open('+f+')','closed('+f+')','surjective('+f+')'].includes(a.repr));
    });
  });
}
export function matchM460(text) {
  if(typeof text!=='string' || text.length>4096) return false;
  const query=text.normalize('NFKC').toLowerCase().replace(/[‐‑–—]/g,'-');
  // Recognize the problem marker at intake or its full cluster of cues.
  // This dispatches a finite control, never adds facts to the rule engine.
  return /^\s*m460\s*[:.—-]/.test(query) ||
    (/\bseparable\b/.test(query) && /\bhausdorff\b/.test(query) &&
     /(?:ω\s*_?1|omega\s*_?1)[ -]*lindel[öo]f/.test(query) &&
     /countable[ -]+tightness/.test(query) && /countable[ -]+pseudo[ -]?character/.test(query) &&
     /\bcontinuum\b/.test(query));
}
