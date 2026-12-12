// Parse Lean output as data. A log line alone never confers proof status.
function category(message){
  if(/ETIMEDOUT|heartbeat|timeout|budget=true/.test(message))return 'budget';
  if(/unknown module|object file|invalid.*import|unknown package|omit additional imports/.test(message))return 'import';
  if(/failed to synthesize|failed to infer instance/.test(message))return 'instance';
  if(/manifest|Lean 4.19|Mathlib 4.19|ENOENT/.test(message))return 'environment';
  return 'elaboration';
}
export function report({stdout,stderr,status},elapsedMs){
  const routes=[],diagnostics=[];
  for(const line of (stdout+'\n'+stderr).split('\n')){
    const i=line.indexOf('BRIDGE_JSON ');
    if(i>=0){
      let r;
      try{r=JSON.parse(line.slice(i+12));}catch{}
      if(r?.schema==='lean-frontier.v1'&&Array.isArray(r.steps)&&Array.isArray(r.pending)){
        const rejected=(r.applicationDiagnostics??[]).map(message=>({category:category(message),message}));
        routes.push({...r,applicationDiagnostics:rejected,
          classification:r.pending.length?'research-hypothesis':'term-awaiting-replay',
          remaining:r.pending.slice(1),conditionalConclusion:r.goal});
        continue;
      }
    }
    if(line.includes('error:')||line.includes('ETIMEDOUT')||line.startsWith('Error:'))
      diagnostics.push({category:category(line),message:line});
  }
  return {schema:'bridge-lean-run.v1',status,elapsedMs,routes,diagnostics,
    mathlib:'c44e0c8ee63ca166450922a373c7409c5d26b00b',lean:'4.19.0',
    classification:routes.length?'inspect-individual-candidates':'abstention',stdout,stderr};
}
