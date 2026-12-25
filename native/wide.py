from check import native, py
import math
import random
import struct

def verify(src):
    expected=py.fmt(py.run(src))
    actual=native(src)
    if actual!=expected:
        if actual is not None:
            for a,b in zip(actual.split(', '),expected.split(', ')):
                if a!=b: raise ValueError(('difference',a,b))
        raise ValueError('output differs')

rng=random.Random(123)
floats=[struct.unpack('>d',rng.getrandbits(64).to_bytes(8,'big'))[0] for _ in range(20000)]
for exponent in range(-1074,1024):
    x=2.0**exponent
    floats.extend((x,math.nextafter(x,0),math.nextafter(x, math.inf)))
floats=list(filter(math.isfinite, floats))
verify(str(floats))
print('Matched',len(floats),'float literals')
n=200000
verify('<<Map> {x:x*x+3}> ['+','.join(map(str,range(n)))+']')
print('Matched Map over',n,'integers')
verify('<<Filter> {x:x <GT> 49999}> ['+','.join(map(str,range(n)))+']')
print('Matched Filter over',n,'integers')
n=100000
verify('<<Fold> {[a,x]:a+x}> [0,['+','.join(['1']*n)+']]')
print('Matched Fold over',n,'integers')
verify('(s=0; for x in [' + ','.join(['1']*n) + '] (s:=s+x); s)')
print('Matched a local update over',n,'integers')
