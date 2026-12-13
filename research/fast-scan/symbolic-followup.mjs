import fs from 'node:fs';
import {catalogueSearchBatch} from '../BridgeProIntake.mjs';
const q=JSON.parse(fs.readFileSync(new URL('SymbolicFollowup.json',import.meta.url),'utf8'));
const hits=catalogueSearchBatch(Object.values(q));
const result=Object.entries(q).map(([id,query],i)=>({id,query,hits:hits[i].map(s=>{
  const p=s.split(' | '); return {kind:p[0],name:p[1],source:p.at(-1)};
})}));
console.log(JSON.stringify(result,null,2));
