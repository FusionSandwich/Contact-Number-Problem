// Reproduce the additional adversarial substring/hidden-mechanism scan.
// Node.js built-ins only. Reads only the inventoried new Lean source files.
import fs from 'node:fs/promises';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
const out=path.dirname(fileURLToPath(import.meta.url));
const summary=JSON.parse(await fs.readFile(path.join(out,'summary.json'),'utf8'));
const inventory=JSON.parse(await fs.readFile(path.join(out,'inventory.json'),'utf8'));
const hidden=[],substring=[];
for(const iv of inventory.filter(x=>x.tree==='new')){
  const text=await fs.readFile(path.resolve(out,'../../../..',summary.new,iv.file),'utf8');
  for(const [index,line] of text.split(/\r?\n/).entries()){
    const hit={file:iv.file,line:index+1,text:line};
    if(/sorryAx|admitAx|skipKernel|trustCompiler|ofReduceBool|ofReduceNat|\bmacro\b|\belab\b/.test(line)) hidden.push(hit);
    if(/sorry|admit|axiom|native_decide|implemented_by|extern|unsafe|opaque|debug\.skipKernelTC/.test(line)) substring.push(hit);
  }
}
await fs.writeFile(path.join(out,'supplement_hidden_mechanisms.json'),JSON.stringify(hidden,null,2)+'\n');
await fs.writeFile(path.join(out,'substring_hits.json'),JSON.stringify(substring,null,2)+'\n');
await fs.writeFile(path.join(out,'substring_hits.txt'),substring.map(x=>`${x.file}:${x.line}: ${x.text}`).join('\n')+'\n');
console.log(JSON.stringify({hidden_hits:hidden.length,substring_hits:substring.length}));
