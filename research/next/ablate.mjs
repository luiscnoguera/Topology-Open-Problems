import {explain} from './explain.mjs';
import {writeFileSync} from 'node:fs';
import assert from 'node:assert/strict';

const specs=[
  ['known','network',{text:'Given owns(H,M); kNetwork(M); pointCountable(M); prove hasPointCountableCsStarNetwork(H)'},'closedMembers(M)'],
  ['known','image',{text:'If R owns N and N is compact-finite and N is a family of closed sets and R is a k-space, must N be closure-preserving?'},null],
  ['adversarial','split',{text:'If C owns E and E is a closed k-network and F is point-countable, must C have a point-countable cs*-network?'},'pointCountable(E)'],
  ['adversarial','closure',{goal:'member(x,L)',premises:['adherent(x,L)']},'closedLabel(L)'],
  ['adversarial','witness',{goal:'commonWitness(U,V)',premises:['eachWitness(U,V)']},'subset(U,V)'],
  ['adversarial','context',{goal:'originalOpen(U,C)',premises:['weakOpen(U,C)']},'originalFiner(C)'],
  ['adversarial','one way',{goal:'equivalent(A,B)',premises:['implies(A,B)']},'abstain'],
  ['adversarial','subsequence',{goal:'commonSubsequence(A,B)',premises:['eachSubsequence(A,B)']},'abstain'],
  ['adversarial','containment',{goal:'subset(A,B)',premises:['meets(A,B)']},'abstain']
];
const rows=[];
for(const [group,id,spec,expected] of specs){
  for(const opts of [{},{index:false},{forward:false},{controls:false}]){
    const r=await explain({schema:'bridge-request.v1',...spec,...opts});
    const c=r.cases[0],best=c.routes[0];
    const first=best?best.first?.atom??null:'abstain';
    assert.equal(first,expected,id);
    const defects=[...new Set([...c.observations,...(best?.repairs??[])].map(d=>d.kind))];
    rows.push({group,id,spec,opts,first,defects,...c.metrics,totalMs:r.totalMs});
  }
}
writeFileSync(new URL('ablation.json',import.meta.url),JSON.stringify(rows,null,2)+'\n');
for(const key of new Set(rows.map(r=>JSON.stringify(r.opts)))){
  const group=rows.filter(r=>JSON.stringify(r.opts)===key);
  console.log(key,group.reduce((n,r)=>n+r.examined,0),group.reduce((n,r)=>n+r.expansions,0),group.filter(r=>r.defects.length).length);
}
