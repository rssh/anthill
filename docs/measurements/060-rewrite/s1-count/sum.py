import sys,collections
C=collections.Counter
def rows(p):
    for l in open(p,errors='replace'):
        f=l.rstrip('\n').split('\t')
        if len(f)<11: continue
        # kind what cols... file pos text | ckind rule place state test
        yield dict(k=f[0],what=f[1],cols=f[2:-8],file=f[-8],pos=f[-7],text=f[-6],ck=f[-5],rule=f[-4],place=f[-3],state=f[-2],test=f[-1])
def load(p,keep):
    seen=set();out=[]
    for r in rows(p):
        if r['rule'].endswith('.induction'): r['ck']='induction'
        if not keep(r) or '__' in r['rule']: continue
        key=(r['k'],r['what'],tuple(r['cols']),r['file'],r['pos'],r['text'],r['rule'],r['place'])
        if key in seen: continue
        seen.add(key); out.append(r)
    return out
def report(R):
    cl={(r['rule'],r['place'],r['text']):r for r in R if r['k']=='clause'}
    print('clauses with a body, by kind:',dict(C(r['ck'] for r in cl.values())),' refused today:',sum(r['state']=='refused-today' for r in cl.values()))
    R=[r for r in R if r['ck'] not in('equation','domain','induction')]
    cid=lambda r:(r['rule'],r['place'])
    for k,name in(('a','(a) own untyped column at a typed position'),('b','(b) value with no proof from a goal, at a typed position')):
        for cls in('type','param','term'):
            S=[r for r in R if r['k']==k and r['cols'][0]==cls]
            if S: print(name,'| at',{'type':'a type','param':'a bare type parameter','term':'Term'}[cls],'| places',len(S),'clauses',len({cid(r) for r in S}),'|',dict(C(r['what'] for r in S)),'| source',dict(C(r['cols'][3].split(':')[0]+('/'+r['cols'][3].split(':')[-1] if ':' in r['cols'][3] else '') for r in S)),'| checked',sum(r['cols'][4]=='checked' for r in S))
    S=[r for r in R if r['k'] in'ab' and len(r['k'])==1]
    print('clauses with a or b, any class:',len({cid(r) for r in S}),' at a type:',len({cid(r) for r in S if r['cols'][0]=='type'}))
    S=[r for r in R if r['k']=='dot']; print('dot on a variable with no proof: places',len(S),'clauses',len({cid(r) for r in S}))
    S=[r for r in R if r['k']=='c']; print('(c) operation with a new variable: places',len(S),'clauses',len({cid(r) for r in S}),dict(C(r['what']+'/'+r['cols'][0]+'/'+r['cols'][3] for r in S)))
    t=[r for r in R if r['k']=='typed-goal']; print('goals on a relation with a typed column:',len(t),' of them at several clauses:',sum(r['what']!='1' for r in t))
    S=[r for r in R if r['k']=='d']; print('(d) choice not known:',len(S),dict(C(r['what'] for r in S)))
    S=[r for r in R if r['k']=='e']; print('(e) no clause applies:',len(S))
    S=[r for r in R if r['k']=='f']; print('(f) goals at a column with no written type:',len(S),dict(C(r['cols'][0]+'/'+r['what'] for r in S)),'relations',len({r['cols'][1] for r in S if r['what']=='type'}))
    S=[r for r in R if r['k']=='g' and r['what']=='body']; print('(g) bodies that get a fill goal:',len(S),'fill goals',sum(int(r['cols'][0]) for r in S))
    S=[r for r in R if r['k']=='g' and r['what']=='cut']; print('    cuts:',len(S),'with a fill goal in front',sum(r['cols'][0]!='0' for r in S))
    for w in('auto','repair'):
        S=[r for r in R if r['k']=='h' and r['what']==w]; print('(h) narrow',w,len(S),C(r['cols'][-1] for r in S).most_common(14))
    S=[r for r in R if r['k']=='written']; print('written check/fill goals:',dict(C(r['what'] for r in S)))
def lines(R,ks):
    for r in R:
        if r['k'] in ks and r['ck'] not in('equation','domain','induction'): print(r['rule'],'|',r['k'],r['what'],'|',' | '.join(r['cols']),'||',r['text'][:90],'||',r['file'])
if __name__=='__main__':
    p,w=sys.argv[1],sys.argv[2]
    R=load(p,lambda r:(r['place'].startswith('anthill/') if w=='lib' else w in r['place'] and not r['place'].startswith('anthill/')))
    report(R) if len(sys.argv)<4 else lines(R,sys.argv[3].split(','))
