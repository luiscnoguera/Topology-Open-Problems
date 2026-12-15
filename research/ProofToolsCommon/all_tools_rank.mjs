// Run from repository root using Node.js. The original snapshot is recorded in README.
import fs from 'node:fs';
function rank(s,i,l) {
const idx=[...s.split("## Index")[1].split("\n## Function spaces")[0].matchAll(/^- \[([^\]]+)\]\(#([^)]+)\)/gm)].map(m=>[m[1],m[2]]);
const rows=i.trimEnd().split("\n").slice(1).map(x=>x.split("\t"));
const ledger=l.trimEnd().split("\n").slice(1).map(x=>x.split("\t"));
const num=x=>+x.slice(1);
const lex=x=>new Set(x.toLowerCase().match(/[a-z]{4,}/g)?.filter(w=>!["that","with","from","this","which","have","using","proof","problems","space","spaces","topological","topology","some","every","there","their","these","only","each","both","then","when","into","group","groups","continuous"].includes(w))??[]);
const sections=idx.map(([name,anchor])=>{let start=s.indexOf("\n### "+name+"\n");if(start<0)start=s.indexOf("\n## "+name+"\n");if(start<0)throw Error("Missing tool: "+name);let end=s.indexOf("\n### ",start+1),end2=s.indexOf("\n## ",start+1);if(end<0)end=s.length;if(end2<0)end2=s.length;const body=s.slice(start,Math.min(end,end2));const ids=[...body.matchAll(/\[(m\d+|P\d+)\]/g)].flatMap(m=>ledger.filter(r=>r[0]===m[1]||r[2]===m[1]).map(r=>num(r[0])));return {name,anchor,ids:[...new Set(ids)],words:lex(name+" "+body.slice(0,2500))}});
const scores=rows.map(r=>{const q=lex(r[2]);const k=num(r[0]);const ranked=sections.map(t=>{const gap=t.ids.length?Math.min(...t.ids.map(n=>Math.abs(k-n))):9999;const near=gap<=1?8:gap<=3?6:gap<=8?4:gap<=20?2:0;const overlap=[...q].filter(w=>t.words.has(w)).length;const score=near+2*overlap+(near?Math.min(2,Math.log2(t.ids.length+1)):0);return {anchor:t.anchor,score,gap,overlap}}).sort((a,b)=>b.score-a.score||a.gap-b.gap||a.anchor.localeCompare(b.anchor));return {id:r[0],ch:r[1],title:r[2],page:r[4],status:r[6],top:ranked.slice(0,3),count:ranked.filter(t=>t.score>=4).length,retained:ranked.filter(t=>t.score>=4)}});
scores.sort((a,b)=>b.top[0].score-a.top[0].score||b.count-a.count);
return {sections,scores,pairs:rows.length*sections.length};
}
const {sections,scores,pairs}=rank(fs.readFileSync('PROOF-TOOLS.md','utf8'),fs.readFileSync('research/pending-inventory/remaining.tsv','utf8'),fs.readFileSync('research/progress-resolutions.tsv','utf8'));
console.log(JSON.stringify({tools:sections.length,pairs,candidates:scores.reduce((n,r)=>n+r.count,0),covered:scores.filter(r=>r.count).length,top:scores.slice(0,10).map(r=>({id:r.id,score:r.top[0].score,tool:r.top[0].anchor}))},null,2));
fs.writeFileSync('research/ProofToolsCommon/ALL-TOOLS-RANK.tsv',['rank\tmarginal\tchapter\tpdf_page\tbest_score\tcandidate_count\tbest_tool\tsecond_tool\tthird_tool',...scores.map((r,j)=>[j+1,r.id,r.ch,r.page,r.top[0].score.toFixed(4),r.count,...r.top.map(x=>x.anchor)].join('\t'))].join('\n')+'\n');
fs.writeFileSync('research/ProofToolsCommon/ALL-TOOLS-CANDIDATES.tsv',['marginal\ttool_anchor\tscore\tdistance_to_linked_marginal\tchapter_token_overlap',...scores.flatMap(r=>r.retained.map(t=>[r.id,t.anchor,t.score.toFixed(4),t.gap,t.overlap].join('\t')))].join('\n')+'\n');
