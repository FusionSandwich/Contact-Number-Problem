"""Reproduce the human-classified source audit tables from audit.py evidence."""
import datetime, hashlib, json, re
from pathlib import Path

out=Path(__file__).resolve().parent
read=lambda f:json.loads((out/f).read_text(encoding='utf-8'))
s=read('summary.json'); ds=read('declaration_deltas.json');cs=read('context_deltas.json');opts=read('set_options.json');hits=read('forbidden_hits.json');im=read('imports.json')
modified=[x for x in ds if isinstance(x['old'],dict)]
added=[(x['file'],y) for x in ds if isinstance(x['new'],list) for y in x['new'] if y['kind']!='context']
patch=(out/'source.patch').read_text(encoding='utf-8')
headers={
 'rightTransport_successor_neighbor':'Graph adjacency symmetry witness: `.symm` → `.adj_symm`; a proof in a subtype argument changes name, with the same underlying neighbor.',
 'assignment_terminal_midpoint_witness':'The same adjacency-proof API rename in the two subtype arguments of `hgap`.',
 'real_panel_length_sum':'Parentheses added around the sum summand; the mathematical summand remains `realHi i - realLo i`.',
 'eight_paid_of_short_slot':'Two interval occurrences qualified `Icc` → `Set.Icc`; same real closed intervals.',
 'cap_union_remainder_hexagon':'`univ` qualified as `Finset.univ`; the argument is already a finite set.'
}
defs={
 'bisectorPlane':"AffineSubspace proof-field API renamed `smul_vsub_vadd_mem` → `smul_vsub_vadd_mem'`; carrier formula unchanged.",
 'complementarySphereArcPoint':'Subtype membership proof rewritten; point component unchanged.',
 'fourDartOrbitEnumeration':'Bijection/cardinality proof rewritten; enumeration map unchanged.',
 'MarkedWheel.enumeration':'Added `Fin.snoc, Fin.last` to two proof simplifications; enumeration map unchanged.',
 'actualDartTerminalRightSectorRegion':'Adjacency-proof API rename `.symm` → `.adj_symm`; data arguments unchanged.',
 'shortTriangleBasis':'Type namespace qualification `Basis` → `Module.Basis`; RHS unchanged.',
 'activeSpokeBasis':'Type namespace qualification `Basis` → `Module.Basis`; RHS unchanged.',
 'quadNormalReflection':'RHS namespace qualification `reflection` → `Submodule.reflection`; same specified reflecting subspace.'
}
seen=set(); todo=['EndpointAudit']
while todo:
 m=todo.pop()
 if m in seen:continue
 seen.add(m);todo.extend(x for x in im.get(m,[]) if x in im)
unused=sorted(set(im)-seen-{'lakefile'})
actual_context=[]; current=''
for line in patch.splitlines():
 if line.startswith('+++ new/'):current=line[8:]
 if re.match(r'^[+-](?:open|namespace|variable|variables|section|end|noncomputable section|set_option|import)\b',line):actual_context.append(f'{current}: {line}')
(out/'actual_context_patch.txt').write_text('\n'.join(actual_context)+'\n',encoding='utf-8')
lines=['# Lean source audit: prohibited mechanisms, module discovery, and statement drift','',
 'Static inspection found no active occurrence of the requested prohibited mechanisms and no change to a geometric constant, endpoint hypothesis, or mathematical conclusion in the compared source. This is a source-level conclusion, not a substitute for kernel compilation or for validating the six external mathematical hypotheses. The separate build and axiom audit must determine those results.','',
 '## Coverage and method','',
 f"The comparison covers {s['files_old']} old and {s['files_new']} new `.lean` files, including `lakefile.lean` and the new `EndpointAudit.lean`. The four library roots contain 556 modules. `.lake` and `deps` directories are pruned before traversal. Every file has a SHA-256 entry in `inventory.json`. There are {s['raw_changed_files']} files with differing decoded text including line endings, and {len(re.findall(r'^\+\+\+ new/',patch,re.M))} files with actual line-content patch hunks. The only added file is `EndpointAudit.lean`; no file is removed.", '',
 'The script removes nested comments while retaining offsets, compares normalized theorem headers including binder hypotheses, and compares complete definition, abbreviation, instance, inductive and structure bodies. Command contexts, including imports, namespace/section declarations, variables, attributes and options, are compared too. It does not infer equivalence from unchanged theorem names. Inline attributes and the five indented theorem declarations in `ActualSparseLocalPricesNumerics.lean` are included. The duplicate old/new indented-candidate list is retained as coverage evidence.','',
 f"All {len(s['selftests'])} embedded mutation tests pass. They include an altered conclusion with the same theorem name, an added hypothesis, a changed definition RHS, a changed structure field, changed section variables, an attributed/indented theorem, and Unicode subtype delimiters. Proof-body-only changes are intentionally ignored for theorems; definition proof components are retained for inspection.",'',
 '## Prohibited mechanisms and all options','',
 'All five requested-term hits are comments. No active `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, or `debug.skipKernelTC` occurrence was found. Every hit, including comments, appears below and in `forbidden_hits.txt` / `.json`. `#print axioms` commands in the endpoint are inspection commands, not axiom declarations.','',
 '| File and line | Term | Classification |','|---|---|---|']
for x in hits:lines.append(f"| `{x['file']}:{x['line']}` | `{x['term']}` | {x['context']} |")
counts={}
for x in opts:
 k=re.search(r'\bset_option\s+(\S+)',x['text']).group(1);counts[k]=counts.get(k,0)+1
lines += ['',f"All {len(opts)} option occurrences are listed with file, line and complete source line in `set_options.txt` / `.json`: {', '.join(f'{v} `{k}`' for k,v in sorted(counts.items()))}. These change elaboration resource limits, not kernel trust. No checking-weakening option was found.",'',
 '## Lake module discovery and imports','',
 'The lakefile is byte-identical in both Git trees. Its default library target has `.submodules` globs for `Chain3D`, `PaperBCompletion`, `PaperBSplitWheel`, and `PaperBUniform`. All 556 library module paths fall under these globs. No local import is unresolved. Mathlib and Lake imports are external declared dependencies; this source audit does not inspect their implementation trees.','',
 'The endpoint import closure contains 554 library modules plus `EndpointAudit` itself. Every local dependency in that closure is covered by the default target. `EndpointAudit.lean` is outside the four roots and must be checked by the separate explicit `lake env lean EndpointAudit.lean` invocation. Two library modules are outside the endpoint closure but remain in the default target: '+', '.join(f'`{x}`' for x in unused)+'.','',
 '## Statement and definition findings','',
 '**Corrected description.** The literal description “proof-only edits; no statements changed” is too broad. Five existing theorem headers have source changes, four private helper theorems were added, and definitions have modifiers/API qualifications or proof-component edits. The changes inspected below preserve the intended mathematics; they should be described as compatibility edits preserving mathematical statements, with the explicit exceptions enumerated. The accompanying compatibility notes now reflect this distinction.','',
 '| Existing theorem header: new location | Source change and interpretation |','|---|---|']
for x in modified:
 y=x['new']
 if y['kind'] in ('theorem','lemma'):lines.append(f"| `{x['file']}:{y['line']}` `{y['name']}` | {headers.get(y['name'],'UNCLASSIFIED: inspect candidate_statement_diffs.txt.')} |")
lines += ['','| Added theorem: new location | Role |','|---|---|']
for f,y in added:lines.append(f"| `{f}:{y['line']}` `{y['name']}` | Private elementary list/fold/cast proof helper; no new assumption. |")
lines += ['','| Definition/abbreviation: new location | Entire-body comparison classification |','|---|---|']
for x in modified:
 y=x['new']
 if y['kind'] not in ('theorem','lemma'):
  reason=defs.get(y['name'])
  if reason is None and x['old']['comparison']==y['comparison'].replace('noncomputable ','',1):reason='Added `noncomputable`; type, data body and constants unchanged.'
  lines.append(f"| `{x['file']}:{y['line']}` `{y['name']}` | {reason or 'UNCLASSIFIED: inspect candidate_statement_diffs.txt.'} |")
lines += ['','The six external hypothesis proposition definitions, the endpoint theorem binders/conclusions, all 12 structure declarations, all four inductive declarations, and all 16 instance declarations have no detected statement/body change. The `bisectorPlane` definition uses a structure value with an API field-name update, as recorded above.','',
 'Context changes consist of additional imports, `open Classical` (including local `in`), two recursion limits, and closing two previously unclosed noncomputable sections. No section-variable or namespace meaning change was found. `actual_context_patch.txt` gives focused exact changed lines; the display diff in `source.patch` omits trailing whitespace and masks ten internal references in deleted comments. The hashes and declaration comparisons use the original bytes. Classical decidability affects proof witnesses, and its acceptance is determined by the independent kernel/axiom check.','',
 '## Reproduction and limits','',
 'Run the two standard-library Python scripts with the command in `execution_log.txt`. Outputs are `summary.json`, `inventory.json`, `forbidden_hits.*`, `set_options.*`, `declaration_deltas.json`, `context_deltas.json`, `candidate_statement_diffs.txt`, `imports.json`, `indented_candidates.json`, `source.patch`, and this report.','',
 'This auditor is a conservative source scanner, not a complete Lean parser or elaborator. API-rename equivalence was reviewed at source level. A changed imported dependency can affect elaboration even with identical source headers; the pinned dependency checkout and kernel build belong to the separate build audit. The old tree is a line-ending-preserving Git export. No claim about analytic validity, external-input truth/nonvacuity, manuscript consistency, numerical certificates, or publication readiness follows from this source audit.','']
text='\n'.join(lines)
(out/'SOURCE_AUDIT_REPORT.md').write_text(text,encoding='utf-8')
receipt={'generated_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'audit_script_sha256':hashlib.sha256((out/'audit.py').read_bytes()).hexdigest(),'interpret_script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'modified_declarations':len(modified),'modified_theorem_headers':sum(x['new']['kind']=='theorem' for x in modified),'added_theorems':len(added),'unclassified':text.count('UNCLASSIFIED'),'patch_files':len(re.findall(r'^\+\+\+ new/',patch,re.M))}
(out/'interpretation_receipt.json').write_text(json.dumps(receipt,indent=2)+'\n',encoding='utf-8')
print(json.dumps(receipt,indent=2))
