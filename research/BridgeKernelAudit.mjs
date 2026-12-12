// Run from a Lake project with mathlib v4.19.0 and its cache:
// node /path/to/research/BridgeKernelAudit.mjs /path/to/original/P82P83NetworkCompression.lean
import { createHash } from "node:crypto";
import { readFileSync, writeFileSync, mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { spawnSync } from "node:child_process";

const pin="41936a3a3cb5e6d06b024dc1dd1cc18cbdec09a4";
const allow=new Set(["propext","Classical.choice","Quot.sound"]);
const here=dirname(fileURLToPath(import.meta.url));
const gitBlob=b=>createHash("sha1").update("blob "+b.length+"\0").update(b).digest("hex");
const checkPin=b=>{if (gitBlob(b)!==pin) throw Error("original Lean source does not match reviewed blob");};
if(!process.argv[2])throw Error("Supply the path to the exact historical Lean module.");
const original=readFileSync(process.argv[2]);
checkPin(original);
let mutationBlocked=false;
try{checkPin(Buffer.concat([original,Buffer.from("\n")]));}catch{mutationBlocked=true;}
if(!mutationBlocked)throw Error("pin control failed");
const wrapper=readFileSync(join(here,"BridgeKernelCertificate.lean"));
const wrapperPin="2b368acc35cf673226fa7ad9ebd80dac2a3857699f48161825bb03b0abe259d2";
if(createHash("sha256").update(wrapper).digest("hex")!==wrapperPin)throw Error("certificate differs from the reviewed source");
const toolchain=spawnSync("lake",["env","lean","--version"],{encoding:"utf8",timeout:20000});
if(toolchain.status!==0||!toolchain.stdout.includes("version 4.19.0,")||!toolchain.stdout.includes("commit 6caaee842e94"))throw Error("expected Lean 4.19.0");
const mathlib=JSON.parse(readFileSync("lake-manifest.json","utf8")).packages.find(p=>p.name==="mathlib");
if(mathlib?.rev!=="c44e0c8ee63ca166450922a373c7409c5d26b00b")throw Error("expected mathlib v4.19.0 checkout");
const dir=mkdtempSync(join(tmpdir(),"bridge-kernel-"));
let output;
try{
  const f=join(dir,"CheckedBridge.lean");
  writeFileSync(f,Buffer.concat([original,Buffer.from("\n"),wrapper]));
  const r=spawnSync("lake",["env","lean","-DwarningAsError=true",f],{encoding:"utf8",timeout:120000,maxBuffer:1024*1024});
  if(r.status!==0)throw Error((r.error?.message||"Lean rejected the wrapper")+"\n"+r.stdout+"\n"+r.stderr);
  output=r.stdout;
}finally{rmSync(dir,{recursive:true,force:true});}
const reports=new Map();
for(const line of output.split(/\r?\n/)){
  const m=line.match(/^'([^']+)' depends on axioms: \[([^\]]*)\]\s*$/);
  if(m)reports.set(m[1],m[2].split(",").map(s=>s.trim()).filter(Boolean));
  const n=line.match(/^'([^']+)' does not depend on any axioms\s*$/);
  if(n)reports.set(n[1],[]);
}
function audit(key){
  const name="BridgeKernelCertificate."+key, used=reports.get(name);
  if(!used)return {key,status:"missing-report"};
  return {key,status:used.every(a=>allow.has(a))?"kernel-checked":"rejected-axiom",used};
}
const results=["checked_same","checked_closure","checked_tainted","unregistered_Q8"].map(audit);
const want=["kernel-checked","kernel-checked","rejected-axiom","missing-report"];
if(results.some((r,i)=>r.status!==want[i]))throw Error("Unexpected gate response "+JSON.stringify(results)+"\n"+output);
console.log(JSON.stringify({sourceBlob:pin,results,expectedTypeRejections:2,mutationBlocked},null,2));
