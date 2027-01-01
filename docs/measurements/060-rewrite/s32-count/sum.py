import sys,collections
C=collections.Counter; S=collections.defaultdict
rows=set(); clauses=set()
for l in open(sys.argv[1],errors='replace'):
    c=l.rstrip('\n').split('\t')
    if len(c)!=11: continue
    place,how,of,ty,src,text,kind,rule,at,pos,test=c
    if rule.endswith('.induction') and not at.startswith('anthill/'): continue
    if place=='clause':
        if not at.startswith('anthill/'): clauses.add((rule,at,kind,test))
        continue
    rows.add((place,how,of,ty,src,text,kind,rule,at,pos,test))
lib=lambda r:r[8].startswith('anthill/')
R=[r for r in rows if not lib(r)]
def cause(r):
    if r[0]=='new': return 'c new variable at an operation'
    if r[0]=='dot': return 'd dot'
    return 'a own column' if r[4]=='own' else 'b value of a goal'
key=lambda r:(r[7],r[8])
print('library rules:',sorted({r[7] for r in rows if lib(r)}))
print('rules in tests with a body, distinct (name, place):',len({(a,b) for a,b,k,t in clauses}))
print('rules refused:',len({key(r) for r in R}),' tests with one:',len({r[10] for r in R}),' kinds:',dict(C(k for _,_,k in {(r[7],r[8],r[6]) for r in R})))
by=S(set); tb=S(set)
for r in R: by[cause(r)].add(key(r)); tb[cause(r)].add(r[10])
for k in sorted(by): print(' ',k,'rules',len(by[k]),'tests',len(tb[k]))
causes=S(set); tc=S(set)
for r in R: causes[key(r)].add(cause(r)[0]); tc[r[10]].add(cause(r)[0])
print('rules by set of causes',dict(C(''.join(sorted(v)) for v in causes.values())))
print('tests by set of causes',dict(C(''.join(sorted(v)) for v in tc.values())))
for w in 'ab':
    print(w,'by place',dict(C(p for p,_ in {(r[0]+'/'+r[1],key(r)) for r in R if cause(r)[0]==w}).most_common()))
print('c by operation',C(o for o,_ in {(r[2],key(r)) for r in R if r[0]=='new'}).most_common(14))
print('b by relation kind',C(o.split('.')[-1] for o,_ in {(r[4],key(r)) for r in R if cause(r)[0]=='b'}).most_common(12))
print('types not known',len({key(r) for r in R if r[3] in('-','?') or r[3].startswith('?')}))
f=C(r[10].split('::')[0] for r in {(0,)*10+(r[10],) for r in R}); print('test files',len(f),f.most_common(12))
unk=lambda t: t in('-','?') or '?' in t or t=='T'
g=S(list)
for r in R: g[key(r)].append(r)
a=[k for k in g if causes[k]=={'a'}]
kn=[k for k in a if not any(unk(r[3]) or r[1]=='param' and unk(r[3]) for r in g[k])]
print('only a:',len(a),' every type found by the load:',len(kn),' files:',len({r[10].split('::')[0] for k in a for r in g[k]}))
law=[k for k in g if any(r[6]=='operation-head' for r in g[k])]
print('laws headed by an operation:',len(law),dict(C(''.join(sorted(causes[k])) for k in law)))
print('constraints:',len([k for k in g if any(r[6].startswith('constraint') for r in g[k])]))
