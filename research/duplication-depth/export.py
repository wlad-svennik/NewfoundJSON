"""Untrusted certificate generator. Lean checks the proposal against the named tree.

The named AST is separate from the proposed invariant. Lean recomputes
lexical binding, closure conversion and code sizes from this tree.
"""
import argparse
import json
from pathlib import Path
import sys

import depth
from depth import nf


class Producer(depth.Analysis):
    def __init__(self, program, bound):
        super().__init__(program, bound)
        self.copy_edges = set()

    def copy(self, v, stamp):
        self.copy_edges.add((v, stamp))
        return super().copy(v, stamp)


def parse(src):
    p = nf.Parser(nf.lex(src)).parse_program()
    env = {}
    fin = nf._PurityChecker(env)
    for name, e, _ in p.defs:
        if name in env:
            raise nf.StratErr(f'duplicate definition {name}')
        nf._check_levels(e, env)
        fin.infer(e)
        env[name] = e
    nf._check_levels(p.expr, env)
    fin.infer(p.expr)
    return p


def history(h):
    return list(reversed(h))


def tag(k, site=0, h=(), w=0):
    return dict(k=k, site=site, h=history(h), w=w)


def row(children):
    fields = 'nil'
    for i, v in reversed(list(children)):
        fields = dict(cell=dict(key=i, item=v, rest=fields))
    return fields


def units(e):
    if e == 'nil' or 'var' in e:
        return 0
    k, y = next(iter(e.items()))
    if k == 'cell':
        return units(y['item']) + units(y['rest'])
    if k == 'atom':
        return 1+y['bits']
    if k == 'prim':
        return 1
    if k == 'lam':
        return 1+units(y['body'])
    if k in ('array','obj'):
        return 1+units(y['xs'])
    if k == 'app':
        return 1+units(y['f'])+units(y['a'])
    if k == 'arith':
        return 1+units(y['a'])+units(y['b'])
    raise ValueError(k)


class Compiler:
    def __init__(self, a):
        self.a = a
        self.id = lambda e: a.number[id(e)]
        self.key = {k:i+1 for i,k in enumerate(sorted(a.keys))}
        self.next = len(a.sites)
        self.reserve = {}
        self.free = {i: sorted(xs) for i,xs in a.free.items()}
        self.globals = []
        self.unaries = {}
        self.width = max([1] + [len(e.items) for e in a.sites if isinstance(e,nf.Array)]
                         + [len(uses) for uses in a.uses.values()])
        self.keys = sorted({0, *range(self.width), *self.key.values(),
                            *(i for us in a.uses.values() for i in us)})
        self.final = self.id(a.program.expr)
        result = self.expr(a.program.expr)
        # Successive global definitions are disjoint synthetic lets.
        future = {i for (b,x),xs in a.uses.items() if b == 0 for i in xs}
        for name, e, _ in reversed(a.program.defs):
            # Occurrences in earlier RHSs stay outside this lambda.
            future.difference_update(a.uses[0,name])
            last = self.last(e)
            captures = [i for i in future if i > last]
            idx = self.fresh()
            self.free[idx] = sorted(captures)
            # The Python parser marks shadowed builtins internally. The native
            # tree uses the original name and distinguishes variables from prims.
            lam = self.function(idx, dict(name=dict(x=name.removesuffix("#global"))), result)
            self.globals.append((idx,self.id(e)))
            result = dict(app=dict(i=self.final,f=lam,a=self.expr(e)))
        self.source = result

    def last(self, e):
        starts = [self.id(rhs) for _,rhs,_ in self.a.program.defs] + [self.final]
        return starts[starts.index(self.id(e))+1]-1

    def fresh(self):
        self.next += 1
        return self.next

    def pattern(self, pat):
        if isinstance(pat,nf.PVar):
            return dict(name=dict(x=pat.name))
        ps = 'endp'
        for j,sub in reversed(list(enumerate(pat.pats))):
            ps = dict(next=dict(i=j,p=self.pattern(sub),ps=ps))
        return dict(tuple=dict(width=len(pat.pats),children=ps))

    def function(self, i, pat, body):
        self.reserve[i] = units(body)
        return dict(lam=dict(i=i,p=pat,body=body))

    def builtin(self,i,h=()):
        return tag({'Map':'map','Filter':'filter','Fold':'fold','If':'cond','Merge':'merge'}.get(self.a.sites[i].name,'test'),i,h)

    def expr(self,e):
        i=self.id(e)
        if isinstance(e,nf.Var):
            if e.is_global and e.name in depth.BUILTINS:
                return dict(prim=dict(i=i,op=self.builtin(i)['k']))
            return dict(var=dict(i=i,x=e.name.removesuffix("#global") if e.is_global else e.name))
        if isinstance(e,nf.Lit):
            nbits = max(1,e.val.bit_length()) if type(e.val) is int else 0
            return dict(atom=dict(i=i,bits=nbits))
        if isinstance(e,nf.Lam):
            return self.function(i,self.pattern(e.pat),self.expr(e.body))
        if isinstance(e,nf.Array):
            return dict(array=dict(i=i,w=len(e.items),xs=row(enumerate(map(self.expr,e.items)))))
        if isinstance(e,nf.Obj):
            fields = [(self.key[k],self.expr(x)) for k,x in e.pairs]
            if i in self.a.fallback:
                fields.append((0,self.expr(self.a.fallback[i])))
            return dict(obj=dict(i=i,xs=row(fields)))
        if isinstance(e,nf.App):
            return dict(app=dict(i=i,f=self.expr(e.fn),a=self.expr(e.arg)))
        if isinstance(e,nf.UnaryOp):
            zero = self.fresh()
            self.unaries[i] = zero
            return dict(arith=dict(i=i,a=self.expr(e.operand),b=dict(atom=dict(i=zero,bits=0))))
        if isinstance(e,nf.BinOp):
            return dict(arith=dict(i=i,a=self.expr(e.left),b=self.expr(e.right)))
        raise TypeError(e)

    def encode(self,t):
        i,h = t.site,t.h
        if t.kind == 'B':
            return self.builtin(i,h)
        if t.kind == 'L':
            return tag('lam',i,h,self.reserve[i])
        return tag({'S':'scalar','P':'part','F':'select','D':'reducer','M':'filter','O':'obj','A':'arr'}[t.kind],i,h,t.width)

    def many(self,ts):
        return [self.encode(t) for t in sorted(ts,key=repr)]

    def evidence(self,d):
        a = self.a
        calls, merges, kids, res = [],[],[],[]
        for key, vals in a.facts.items():
            if not vals: continue
            if key[0] == 'R':
                res.append([[key[1],history(key[2])],self.many(vals)])
            elif isinstance(key[0],depth.Tag):
                t,k = key
                if t.kind in {'P','F','D'} or k is None:
                    k = 0
                elif t.kind == 'O':
                    k = self.key[k]
                kids.append([[self.encode(t),k],self.many(vals)])
        # Only calls, merges and unary operands give rise to evidence here.
        entries = (k for k in a.done if k[0] in ('call', 'merge') or
                   (k[0] == 'enter' and k[1] in self.unaries))
        for key in sorted(entries, key=repr):
            if key[0] in ('call','merge'):
                pair = [self.encode(key[1]),self.encode(key[2])]
                if key[0] == 'call':
                    calls.append([pair,self.many(a.facts[key])])
                else:
                    merges.append(pair)
            if key[0]=='enter' and key[1] in self.unaries:
                res.append([[self.unaries[key[1]],history(key[2])],
                            [tag('scalar',h=[0]*len(key[2]))]])
        root = self.many(a.facts['R',self.final,()])
        for i,j in self.globals:
            lam = tag('lam',i,w=self.reserve[i])
            res.append([[i,[]],[lam]])
            for t in self.many(a.facts['R',j,()]):
                calls.append([[lam,t],root])
        return dict(n=self.width,d=d,keys=self.keys,res=res,kids=kids,
                    answers=calls,merges=merges,free=sorted(self.free.items()),root=root,
                    copies=[[self.encode(t),j] for t,j in sorted(a.copy_edges,key=repr)])


def request(src,d):
    a = Producer(parse(src),d)
    compiler = Compiler(a)
    a.run()
    return dict(source=compiler.source,depth=d,evidence=compiler.evidence(d))


def dump(x):
    return json.dumps(x,separators=(',',':'))


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    depth.add_depth_argument(parser)
    parser.add_argument('file',nargs='?',type=Path)
    args=parser.parse_args()
    try:
        src=args.file.read_text() if args.file else sys.stdin.read()
        print(dump(request(src,args.depth)))
    except (depth.DepthError,nf.NewfoundJSONErr,ValueError,RecursionError) as ex:
        sys.exit(str(ex))
