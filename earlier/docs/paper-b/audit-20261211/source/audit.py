"""Read-only source audit; Python 3 standard library only. No Lean elaboration.
Usage: python -B audit.py --old PATH --new PATH --out PATH
All writes are limited to --out (the assigned evidence directory).
"""
import argparse, collections, datetime, difflib, hashlib, json, os, re
from pathlib import Path

ROOTS = ('Chain3D', 'PaperBCompletion', 'PaperBSplitWheel', 'PaperBUniform')
FORBIDDEN = re.compile(r'\b(?:sorry|admit|axiom|native_decide|implemented_by|extern|unsafe|opaque)\b|debug\.skipKernelTC')
MOD = r'(?:(?:private|protected|noncomputable|unsafe|partial|nonrec)\s+)*'
DECL = re.compile(r'^'+MOD+r'(theorem|lemma|def|abbrev|opaque|axiom|structure|class|inductive|instance|example)\b')
COMMAND = re.compile(r'^(?:'+MOD+r'(?:theorem|lemma|def|abbrev|opaque|axiom|structure|class|inductive|instance|example)|import|open|namespace|section|end|variable|variables|universe|universes|set_option|attribute|local|scoped|notation|infixl|infixr|infix|prefix|postfix|syntax|macro|macro_rules|elab|elab_rules|export|include|omit|noncomputable\s+section|mutual|initialize|builtin_initialize|package|require|lean_lib|lean_exe|target)\b|^#\w+|^@\[')
TOKEN = re.compile(r'"(?:\\.|[^"\\])*"|«[^»]*»|\w[\w\'.]*|:=|=>|->|←|→|\S')

def mask_comments(s):
    """Preserve offsets/newlines. Nested /- -/ comments; quoted strings protected."""
    out = list(s); states = ['code'] * len(s); i = 0; depth = 0
    while i < len(s):
        if depth:
            n = 2 if s.startswith('/-', i) or s.startswith('-/', i) else 1
            if s.startswith('/-', i): depth += 1
            elif s.startswith('-/', i): depth -= 1
            for j in range(i, min(i+n,len(s))):
                states[j] = 'comment'
                if s[j] != '\n': out[j] = ' '
            i += n
        elif s.startswith('--', i):
            end = s.find('\n',i)
            if end < 0: end = len(s)
            for j in range(i,end): out[j] = ' '; states[j] = 'comment'
            i = end
        elif s.startswith('/-',i):
            depth = 1
            for j in (i,i+1): out[j] = ' '; states[j] = 'comment'
            i += 2
        elif s[i] == '"':
            start = i; i += 1
            while i < len(s):
                if s[i] == '\\': i += 2
                elif s[i] == '"': i += 1; break
                else: i += 1
            for j in range(start,min(i,len(s))): states[j] = 'string'
        else: i += 1
    if depth: raise ValueError('unclosed block comment')
    return ''.join(out), states

def toks(s): return TOKEN.findall(s)
def norm(s): return ' '.join(toks(s))
def line_at(s, off): return s.count('\n',0,off)+1
def boundary(s):
    # Header separator at balanced delimiter depth zero; return location or None.
    depth = 0
    for t in TOKEN.finditer(s):
        v=t.group()
        if v in ('(', '[', '{', '⟨'): depth += 1
        elif v in (')', ']', '}', '⟩'): depth -= 1
        elif depth == 0 and v in (':=', 'where'): return t.start()
    return None

def commands(s):
    masked, states = mask_comments(s)
    lines = masked.splitlines(keepends=True); off=0; starts=[]; indented=[]
    for line in lines:
        # This library uses column-zero commands. Indented candidates are logged.
        if COMMAND.match(line) or DECL.match(line.lstrip()): starts.append(off)
        if line[:1].isspace() and DECL.match(line.lstrip()) and not line.lstrip().startswith('classical'):
            indented.append((line_at(s,off),line.strip()))
        off += len(line)
    chunks=[]
    for k,a in enumerate(starts):
        b = starts[k+1] if k+1<len(starts) else len(s)
        text=masked[a:b].strip(); declaration_text=re.sub(r'^(?:@\[[^\]]*\]\s*)+', '', text); m=DECL.match(declaration_text)
        if m:
            kind=m.group(1); rest=declaration_text[m.end():].lstrip()
            name=(TOKEN.findall(rest) or ['<anonymous>'])[0] if kind not in ('instance','example') else '<anonymous>'
            cut=boundary(text)
            keytext=text[:cut] if cut is not None and kind in ('theorem','lemma','example') else text
            chunks.append(dict(line=line_at(s,a),kind=kind,name=name,comparison=norm(keytext),text=text))
        else: chunks.append(dict(line=line_at(s,a),kind='context',name='',comparison=norm(text),text=text))
    return chunks,indented

def files(root):
    found={}
    for current,dirs,names in os.walk(root):
        dirs[:] = [x for x in dirs if x not in ('.lake','deps')]
        for name in names:
            if name.endswith('.lean'):
                p=Path(current)/name;found[p.relative_to(root).as_posix()]=p
    return found
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def jsonwrite(path,obj): path.write_text(json.dumps(obj,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')

def selftest():
    cases=[]
    def test(name,a,b,changed=True):
        ac,_=commands(a);bc,_=commands(b)
        ok=([x['comparison'] for x in ac] != [x['comparison'] for x in bc]) == changed
        cases.append(dict(name=name,passed=ok))
    test('same theorem name altered conclusion','theorem t : True := by trivial','theorem t : False := by trivial')
    test('same theorem name added hypothesis','theorem t : True := by trivial','theorem t (h : False) : True := by trivial')
    test('changed def RHS','def c : Nat := 7','def c : Nat := 8')
    test('changed structure field','structure S where\n  x : Nat','structure S where\n  x : Int')
    test('proof body intentionally excluded','theorem t : True := by trivial','theorem t : True := True.intro',False)
    test('nested comments intentionally excluded','def c := 7 /- a /- inner -/ b -/','def c := 7',False)
    test('string content retained','def s := "sorry"','def s := "admit"')
    test('section hypothesis retained','variable (h : True)\ntheorem t : True := h','variable (h : False)\ntheorem t : True := h')
    test('anonymous example header','example : True := by trivial','example : False := by trivial')
    test('where definition body','def c : Nat where\n  x := 7','def c : Nat where\n  x := 8')
    test('indented theorem after other theorem','theorem t : True := by trivial\n theorem u : True := by trivial','theorem t : True := by trivial\n theorem u : False := by trivial')
    test('attributed theorem header','@[simp] theorem t : True := by trivial','@[simp] theorem t : False := by trivial')
    test('unicode subtype delimiters and ignored proof','theorem t : (⟨1,by trivial⟩ : S) = z := by exact h','theorem t : (⟨1,by trivial⟩ : S) = z := by simpa using h',False)
    if not all(x['passed'] for x in cases): raise AssertionError(cases)
    return cases

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--old',type=Path,required=True);ap.add_argument('--new',type=Path,required=True);ap.add_argument('--out',type=Path,required=True);a=ap.parse_args()
    a.out.mkdir(parents=True,exist_ok=True)
    old,new=files(a.old),files(a.new)
    result=dict(timestamp_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),old='dec3/lean',new='lean',files_old=len(old),files_new=len(new),added=sorted(new.keys()-old.keys()),removed=sorted(old.keys()-new.keys()),selftests=selftest())
    inventory=[];hits=[];options=[];deltas=[];contexts=[];unparsed=[];counts=collections.Counter();patches=[];rawchanged=[]
    data={};source={}
    for label,fs in (('old',old),('new',new)):
        data[label]={};source[label]={}
        for rel,p in sorted(fs.items()):
            raw=p.read_bytes();s=raw.decode('utf-8-sig');source[label][rel]=s;masked,states=mask_comments(s); cs,ind=commands(s); data[label][rel]=cs
            inventory.append(dict(tree=label,file=rel,sha256=hashlib.sha256(raw).hexdigest(),bytes=len(raw),lines=s.count('\n')+1,declarations=sum(x['kind']!='context' for x in cs)))
            unparsed.extend(dict(tree=label,file=rel,line=n,text=t) for n,t in ind)
            for c in cs: counts[label+':'+c['kind']]+=1
            if label=='new':
                for m in FORBIDDEN.finditer(s):
                    ln=line_at(s,m.start());hits.append(dict(file=rel,line=ln,term=m.group(),context=states[m.start()],text=s.splitlines()[ln-1]))
                for m in re.finditer(r'\bset_option\b',s):
                    ln=line_at(s,m.start());options.append(dict(file=rel,line=ln,context=states[m.start()],text=s.splitlines()[ln-1]))
    for rel in sorted(old.keys()&new.keys()):
        os=source['old'][rel];ns=source['new'][rel]
        if os!=ns: rawchanged.append(rel)
        oc=data['old'][rel];nc=data['new'][rel]
        # Sequence alignment on kind/name; comparisons remain independent of names.
        sm=difflib.SequenceMatcher(a=[(x['kind'],x['comparison'] if x['kind']=='context' else x['name']) for x in oc],b=[(x['kind'],x['comparison'] if x['kind']=='context' else x['name']) for x in nc],autojunk=False)
        for tag,i,j,k,l in sm.get_opcodes():
            pairs=zip(oc[i:j],nc[k:l]) if tag=='equal' else []
            if tag!='equal':
                deltas.append(dict(file=rel,change=tag,old=oc[i:j],new=nc[k:l]));continue
            for x,y in pairs:
                if x['comparison']!=y['comparison']:
                    item=dict(file=rel,change='modified',old=x,new=y)
                    (contexts if x['kind']=='context' else deltas).append(item)
        if os!=ns:
            patches.extend(difflib.unified_diff(os.splitlines(),ns.splitlines(),fromfile='old/'+rel,tofile='new/'+rel,lineterm=''))
    result.update(raw_changed_files=len(rawchanged),declaration_counts=dict(counts),declaration_deltas=len(deltas),context_deltas=len(contexts),forbidden_hits=len(hits),active_forbidden_hits=sum(x['context']=='code' for x in hits),set_option_occurrences=len(options),indented_candidates=len(unparsed))
    modules={rel[:-5].replace('/','.') for rel in new if rel!='lakefile.lean'}
    imports={};unknown=[]
    for rel,p in sorted(new.items()):
        s,_=mask_comments(source['new'][rel]); ms=[]
        for m in re.finditer(r'^import\s+([^\n]+)',s,re.M):
            for mod in m.group(1).split():
                ms.append(mod)
                if mod not in modules and mod!='Lake' and not mod.startswith(('Mathlib.','Mathlib','Lean.','Init.','Std.','Batteries.')):
                    unknown.append(dict(file=rel,line=line_at(s,m.start()),module=mod))
        imports[rel[:-5].replace('/','.')]=ms
    covered=sorted(x for x in modules if x.split('.')[0] in ROOTS and '.' in x)
    uncovered=sorted(modules-set(covered))
    seen=set();todo=['EndpointAudit']
    while todo:
        m=todo.pop()
        if m in seen:continue
        seen.add(m);todo.extend(x for x in imports.get(m,[]) if x in modules)
    result['discovery']=dict(roots=list(ROOTS),covered_count=len(covered),uncovered=uncovered,endpoint_local_closure_count=len(seen),endpoint_closure_uncovered=sorted(seen-set(covered)),unknown_imports=unknown,lakefile_identical=source['old']['lakefile.lean']==source['new']['lakefile.lean'],lakefile_normalized_identical=norm(source['old']['lakefile.lean'])==norm(source['new']['lakefile.lean']))
    jsonwrite(a.out/'summary.json',result);jsonwrite(a.out/'inventory.json',inventory);jsonwrite(a.out/'forbidden_hits.json',hits);jsonwrite(a.out/'set_options.json',options);jsonwrite(a.out/'declaration_deltas.json',deltas);jsonwrite(a.out/'context_deltas.json',contexts);jsonwrite(a.out/'indented_candidates.json',unparsed);jsonwrite(a.out/'imports.json',imports)
    # Keep the exported display free of internal references from removed comments.
    # Declaration comparisons and file hashes above use the untouched input.
    patches = [re.sub(r'\bPR\s*#?\d+', '[earlier source]', line).rstrip()
               if line.startswith('-') else line.rstrip() for line in patches]
    (a.out/'source.patch').write_text('\n'.join(patches)+'\n',encoding='utf-8')
    (a.out/'raw_changed_files.txt').write_text('\n'.join(rawchanged)+'\n',encoding='utf-8')
    for name,items in [('forbidden_hits',hits),('set_options',options)]:
        (a.out/(name+'.txt')).write_text('\n'.join(f"{x['file']}:{x['line']}: [{x['context']}] {x['text']}" for x in items)+'\n',encoding='utf-8')
    diffs=[]
    for item in deltas+contexts:
        x=item['old'];y=item['new'];
        if isinstance(x,list): diffs.append(json.dumps(item,ensure_ascii=False,indent=2));continue
        diffs.extend(difflib.unified_diff(x['text'].splitlines(),y['text'].splitlines(),fromfile=f"old/{item['file']}:{x['line']} ({x['kind']} {x['name']})",tofile=f"new/{item['file']}:{y['line']}",lineterm=''))
    (a.out/'candidate_statement_diffs.txt').write_text('\n'.join(diffs)+'\n',encoding='utf-8')
    print(json.dumps(result,ensure_ascii=False,indent=2))

if __name__=='__main__':main()
