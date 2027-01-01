"""typ.py <tests.tsv> <root> [apply] : write the missing types in the test programs under <root>/rustland"""
import sys,re,os,collections,glob
tsv,root=sys.argv[1:3]; apply='apply' in sys.argv
R=root+'/rustland/'
files={}
for p in glob.glob(R+'*/tests/**/*.rs',recursive=True): files.setdefault(os.path.basename(p)[:-3],[]).append(p)
SUBJ=re.compile(r'krbx3|dapcn|mp9c8|wf14z|v69ps|c0gk0|wi742|wi1056|wi1104|a3fy2|0h77h|8k7w0|9bkz4')
WORDS=re.compile(r'untyped (?:column|rule|head|clause)|no written type|writes no type|with no type\b|untyped|inferred (?:bound|type|column)|infers|head column|check-only',re.I)
need=collections.OrderedDict(); C=collections.Counter()
for l in open(tsv,errors='replace'):
    f=l.rstrip('\n').split('\t')
    if f[0]!='w' or len(f)!=15: 
        if f[0]=='w': C['odd line']+=1
        continue
    _,var,cls,ty,others,sort,whole,_file,_pos,_t,ck,rule,place,state,test=f
    if ck in('equation','domain','induction') or rule.endswith('.induction') or place.startswith('anthill/') or place=='?' or test=='main': continue
    mod=test.split('::')
    m=next((x for x in mod if x in files),None)
    need.setdefault((m,whole),{}).setdefault(var,set()).add((cls,ty,others,sort)); need[(m,whole)].setdefault('#',set()).add(test)
    if m is None: C['file not found']+=1
PRE={'Int64','String','Bool','Float','List','Option','Pair','Map','Set','Stream','Result','Unit','BigInt','Decimal'}
edits=collections.defaultdict(list); skipped=collections.Counter(); hand=[]
def rx(w):
    w=w.replace('\\n','\n').replace('\\\\','\\')
    out=[]
    for tok in re.split(r'(\s+|")',w):
        if not tok: continue
        if tok.isspace(): out.append(r'(?:\s|\\n|\\\n)+')
        elif tok=='"': out.append(r'\\?"')
        else: out.append(re.escape(tok).replace(r'\{',r'\{\{?').replace(r'\}',r'\}\}?'))
    return ''.join(out)
src={}
for (m,whole),vs in need.items():
    tests=vs.pop('#')
    if m is None or len(files[m])!=1: skipped['no file']+=1; continue
    p=files[m][0]; s=src.setdefault(p,open(p).read())
    if SUBJ.search(m): skipped['subject file']+=1; continue
    if WORDS.search(s) and 'words' in sys.argv: skipped['says untyped']+=1; continue
    ok={}
    for v,ts in vs.items():
        if len(ts)>1: skipped['two types']+=1; continue
        cls,ty,others,sort=next(iter(ts))
        if cls!='type': skipped['type not known']+=1; continue
        if others!='alone': skipped['others '+others]+=1; continue
        if '?' in ty or '->' in ty or '{' in ty or '(' in ty: skipped['odd type']+=1; continue
        ok[v]=re.sub(r'\b[A-Z]\w* = ','',ty)
    if not ok: continue
    ms=list(re.finditer(rx(whole),s))
    if not ms: skipped['text not found']+=1; hand.append((m,whole)); continue
    for x in ms:
        head=x.group(0); end=head.find(':-'); end=len(head) if end<0 else end
        for v,ty in ok.items():
            y=re.search(r'\?'+re.escape(v)+r'\b(?!\s*:(?!-))',head[:end])
            if not y: skipped['var not in head']+=1; continue
            edits[p].append((x.start()+y.end(),ty)); C['edits']+=1
def program(s,at):
    # the string literal around `at`: from the last line that has `namespace` or a raw/plain opening
    a=max(s.rfind('namespace ',0,at),0); b=s.find('\n}\n',at); return a,(b if b>0 else len(s))
for p,es in edits.items():
    s=src[p]; imp=set()
    for at,ty in sorted(set(es),reverse=True):
        a,b=program(s,at); prog=s[a:b]
        def name(mm):
            n=mm.group(0)
            if n in PRE and not re.search(r'import [^\n]*\{[^}]*\b'+n+r'\b',prog) and not re.search(r'import anthill\.prelude\.'+n+r'\b(?!\.)',prog):
                return 'anthill.prelude.'+n
            return n
        s=s[:at]+': '+re.sub(r'[\w.]+',name,ty)+s[at:]
    if apply: open(p,'w').write(s)
print(dict(C)); print(dict(skipped)); print('files',len(edits),'edits',sum(len(set(e)) for e in edits.values()))
q=sum('anthill.prelude' in 1*'' for _ in ())
if 'hand' in sys.argv:
    for h in hand[:40]: print(h)
