"""End-to-end checks across the Python/Lean boundary, including hostile tables."""
from collections import Counter
import json
from pathlib import Path
from certified import replay, request, depth

def proof(src):
    d = depth.check(src,6)
    return request(src,d)

def tests():
    local = Path(__file__).resolve().parent / 'examples'
    shared = depth.REPO / 'examples'
    ex = {p.stem: p.read_text() for p in (shared/'failover.nfj', local/'four.nfj',
                                           local/'grid.nfj', shared/'overlay.nfj')}
    repo = json.loads((depth.REPO/'native'/'programs.json').read_text())
    filtered = '<<Filter> {x:<x> "ok"}> [{"ok":false},{"ok":true}]'
    folded = '<<Fold> {[a,x]:a+x}> [0,[1,2]]'
    extra=[
        (shared/'fibonacci.nfj').read_text(),
        '<<Fold> {[a,x]:a+a}> [1,[0,0,0]]',
        '<<Fold> {[[a,b],x]:[b,a-b]}> [[0,1],[0,0]]',
        folded, 'Fold', '<Fold> {[a,x]:x}', '<<Fold> {[a,x]:a+x}> [0,[]]',
        '<<Fold> {[[a,b],x]:[a+x,b+1]}> [[0,0],[2,3]]',
        '<<Fold> {[a,x]:[a,x]}> [0,[1,2]]',
        'SUM=<Fold> {[s,x]:s+x}; [<SUM> [1,[2,3]],<SUM> [0,[1]]]',
        '(s=0;for row in [[1,2],[3,4]] (for x in row (s:=s+x));s)',
        filtered, (shared/'paid.nfj').read_text(),
        '<<Filter> Not> []', '<<Filter> {x:1/0}> [1,2]',
        '<<Filter> Not> <<Filter> Not> [true,false]',
        'let [[$flag,$f]]=<<Filter> {[$yes,$g]:$yes}> [[false,{x:x}],[true,<Filter> Not]] in {<$f> [false,true]}',
        'let x=3; x=x+1 in x',
        'let x=2; [x,y]=[x,x] in [x,y,y]',
        'let x=5 in [{x:x},x]',
        'let x=2; y= -(x*x); z=y*y in z',
        'let [x,[y,z]]=[1,[2,3]] in [x,y,z]',
        'A=1; B=<Map> {y:A}; <B> [0,1]',
        'A=3; B={x:A}; C={y:B}; [C,C]',
        'M={"k":{"a":0}} <Merge> {"k":{"cb":{y:[y,y]}}}; <<<M> "k"> "cb"> 4',
        '<({} <Merge> {"k":1,x:[x,x]})> "z"',
        'let x=3; x=x*x in <<Map> {y:{z:x}}> [1,2]',
        '<{$x: <<Map> {y:$x}> [0,0]}> '*4+'0',
        '<<Map> {x: <<Map> {y:x}> [0,0]}> [0,0]',
        'F=<Map> {y:y}; [<F> [0,1], <F> [2,3]]',
        '[[0,1], [2,3]]',
        'let x=2; x=x*x; x=x*x; x=x*x in x',
        'let $f={x:x} in {"id":<$f> 0}',
        '<If> [true, 1, <{x:[x,x]}> 0]',
        '<3> 4',
    ]
    good = [proof(s) for s in [*ex.values(),*repo,*extra]]
    bad = {}
    def damage(name,src=ex['four']):
        item=proof(src)
        bad[name]=item
        return item['evidence']
    damage('no calls')['answers'].clear()
    damage('missing root')['root'].clear()
    damage('missing copies')['copies'].clear()
    damage('missing free slots')['free'].clear()
    damage('bad callback',ex['grid'])['kids'].clear()
    damage('merge omission',ex['overlay'])['merges'].clear()
    damage('insufficient width',ex['grid'])['n']=1
    damage('inflated width')['n']=10**8
    damage('depth mismatch')['d']=8
    damage('depth overflow')['d']=2
    bad['depth overflow']['depth']=2
    damage('false zero-depth claim','let x=2; x=x*x in x')['d']=0
    bad['false zero-depth claim']['depth']=0
    # The only scalar duplication here is inside a closure copied by Map.
    e=damage('hidden capture','let x=3 in <<Map> {y:{z:x}}> [1,2]')
    e['copies']=[(t,i) for t,i in e['copies'] if t['k']!='scalar']
    for kind in ['reducer', 'lam']:
        e = damage('missing fold copy ' + kind, folded)
        e['copies'] = [(t, j) for t, j in e['copies'] if t['k'] != kind]
    e = damage('missing fold call', folded)
    e['answers'] = [row for row in e['answers'] if row[0][0]['k'] != 'lam']
    for name,history in [('seed', []), ('result', [0])]:
        e = damage('missing fold ' + name, folded)
        for (t, _), values in e['answers']:
            if t['k'] == 'reducer':
                values[:] = [v for v in values if v['h'] != history]
    e = damage('missing fold feedback', folded)
    for (t, i), values in e['kids']:
        if t['k'] == 'arr' and t['h'] == [-1] and i == 0:
            values[:] = [v for v in values if not v['h']]
    e = damage('missing filter split', filtered)
    e['copies'] = [(t, j) for t, j in e['copies'] if t['k'] != 'arr']
    e = damage('missing predicate call', filtered)
    e['answers'] = [row for row in e['answers'] if row[0][0]['k'] != 'lam']
    e = damage('missing mask', filtered)
    e['kids'] = [row for row in e['kids'] if row[0][0]['k'] != 'filter']
    e = damage('missing empty result', filtered)
    for (f, _), values in e['answers']:
        if f['k'] == 'select':
            values[:] = [t for t in values if t['w'] != 0]
    e = damage('missing survivor move', filtered)
    # Only omit the later object from the width-one array.
    values, = [v for (t, i), v in e['kids'] if t['k'] == 'arr' and t['w'] == 1]
    assert len(values) == 2
    values.remove(max(values, key=lambda t: t['site']))
    # No inference data is changed in these source-only edits.
    damage('changed binding')
    bad['changed binding']['source']['app']['f']['lam']['p']['name']['x']='other'
    damage('false array width','[1,2]')
    bad['false array width']['source']['array']['w']=1
    damage('bad site','let x=1 in [x,x]')
    fields=bad['bad site']['source']['app']['f']['lam']['body']['array']['xs']['cell']
    fields['rest']['cell']['item']['var']['i']=fields['item']['var']['i']
    damage('more uses','let x=2 in x')
    body=bad['more uses']['source']['app']['f']['lam']['body']
    bad['more uses']['source']['app']['f']['lam']['body']={'arith':dict(i=82,a=body,b=dict(var=dict(i=83,x='x')))}
    lines = replay(good+list(bad.values()))
    for i,(item,reply) in enumerate(zip(good,lines)):
        if not reply.startswith('VERIFIED d='+str(item['depth'])+' size='):
            raise RuntimeError(f'Unexpected rejection at positive input {i}: {reply}')
    for name,reply in zip(bad,lines[len(good):]):
        if reply!='REJECTED': raise RuntimeError('Unexpected acceptance: '+name)
    for k,line in zip(ex,lines): print(f'{k}: {line}')
    print(f'{len(repo)} repository inputs, {len(extra)} additional checks, {len(ex)} examples passed')
    print('Depths:',sorted(Counter(item['depth'] for item in good).items()))
    print(f'{len(bad)} invalid proposals rejected:',', '.join(bad))
    for src in ['let x=2'+'; x=x*x'*80+' in x', '<{x:[x,x]}> '*35+'0']:
        try: request(src,3)
        except depth.DepthError: continue
        raise RuntimeError('inference should have failed')
    print('2 oversized programs rejected before execution')

if __name__=='__main__': tests()
