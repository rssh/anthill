import sys,collections
seen=set(); R=collections.OrderedDict()
for p in sys.argv[2:]:
    for l in open(p,errors='replace'):
        f=l.rstrip('\n').split('\t')
        if len(f)<11: continue
        k=f[0]; ck,rule,place,state,test=f[-5:]
        lib=place.startswith('anthill/')
        if ck in('equation','domain','induction') or rule.endswith('.induction') or '__' in rule or lib!=(sys.argv[1]=='lib'): continue
        d=R.setdefault((place,rule),{'w':[], 'o':set(),'state':state})
        if k=='w' and (f[1],f[2],f[3]) not in d['w']: d['w'].append((f[1],f[2],f[3])); d['t']=f[-6]
        if k in 'ab' and len(k)==1 and not (f[2]=='term' or f[2]=='param' and f[1]=='construction'):
            if k=='b' or f[5]!='own': d['o'].add(f'{k} {f[1]} {f[3]}: {f[4]} <- {f[5]} [{f[-6]}]')
        if k in('c','dot'): d['o'].add(f'{k} {f[1]} {f[3]} {f[4]} [{f[-6]}]')
for (place,rule),d in R.items():
    if d['w'] or d['o']:
        print(place,rule,'|',d.get('t',''),'|',', '.join(f'?{a}: {t}' if c=='type' else f'?{a}: <{c} {t}>' for a,c,t in d['w']))
        for o in sorted(d['o']): print('     ',o)
