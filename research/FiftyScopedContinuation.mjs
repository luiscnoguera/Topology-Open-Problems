import {readFileSync,writeFileSync} from 'node:fs';
import {resolve} from 'node:path';
const root=resolve(process.argv[2]||'detector');
const file=resolve(root,'research/BridgeDetector.mjs');
const src=readFileSync(file,'utf8');
const {detect,rules}=await import('data:text/javascript;base64,'+Buffer.from(src+'\nexport {detect,rules};').toString('base64'));
const tasks=[
 {id:'P84',fullGoal:'closed countable-to-one metric image',scope:'unsupported: rule grammar has no typed closed-map/fiber-cardinality conclusion'},
 {id:'P88',fullGoal:'sigma locally finite k-network',scope:'unsupported: locally countable/finite layers and k-semi-stratification absent'},
 {id:'P89',fullGoal:'sigma locally countable weak base',scope:'unsupported full goal; subgoal closed cs-star network only',question:'point-countable closed k-network in a regular space',target:'point_countable_csstar',manual:'P88 route 1 closes each locally countable layer; the resulting union is still point-countable. All facts refer to that SAME closed network; original sigma-local incidence is proved manually.'},
 {id:'P69',fullGoal:'metrizable consonant non-completely-metrizable space exists in ZFC',scope:'unsupported: no existence, completion, game or consonance rule'},
 {id:'P70',fullGoal:'real-harmonicity, real-consonance, real-concordance',scope:'unsupported full goal; direct greatest splitting closure subgoal only',question:'Direct closure of the greatest splitting function space; arbitrary domains and targets.',target:'direct_greatest_splitting_closure',manual:'Y and Z=R fixed, both arbitrary in the theorem. The k-space and compactly generated C_k hypotheses cannot be expressed in this rule language. The compact-parameter recovery is a separate manual/Lean proof.'}
];
const out=tasks.map(t=>({...t,chain:t.target?detect(t.question,t.target):null,source:t.target?rules.filter(r=>detect(t.question,t.target).route.includes(r.id)).map(r=>({id:r.id,by:r.by,names:r.names,need:r.need,gives:r.gives})):[]}));
for(const x of out)console.log('SCOPED '+JSON.stringify(x));
writeFileSync('scoped-continuation-traces.json',JSON.stringify(out,null,2)+'\n');
