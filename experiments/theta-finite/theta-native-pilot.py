import ctypes as C
import time

class Z(C.Structure):
    _fields_ = [('alloc', C.c_int), ('size', C.c_int), ('limbs', C.POINTER(C.c_ulong))]

gmp = C.CDLL('libgmp.so.10')
def bind(name, args, result=None):
    fn = getattr(gmp, '__gmpz_' + name)
    fn.argtypes = args
    fn.restype = result
    return fn
PZ = C.POINTER(Z)
init = bind('init', [PZ])
clear = bind('clear', [PZ])
imp = bind('import', [PZ, C.c_size_t, C.c_int, C.c_size_t, C.c_int, C.c_size_t, C.c_void_p])
mul = bind('mul', [PZ, PZ, PZ])
div2 = bind('fdiv_q_2exp', [PZ, PZ, C.c_ulong])
get = bind('get_ui', [PZ], C.c_ulong)

def factors(n):
    out = []
    d = 2
    while d*d <= n:
        if n%d == 0:
            out.append(d)
            while n%d == 0: n //= d
        d += 1
    if n > 1: out.append(n)
    return out

def primitive(p):
    fs = factors(p-1)
    for a in range(2,p):
        if all(pow(a,(p-1)//q,p) != 1 for q in fs): return a

def calc(p):
    start=time.perf_counter(); g=primitive(p); n=p-1
    digits=[]; x=1
    for _ in range(n):
        digits.append(x%2)
        x=x*g%p
    tword=time.perf_counter()
    packed=b''.join(bytes([v,0,0,0,0]) for v in digits)
    rev=b''.join(bytes([v,0,0,0,0]) for v in reversed(digits))
    a,r,prod,shift=Z(),Z(),Z(),Z()
    for z in (a,r,prod,shift): init(C.byref(z))
    imp(C.byref(a),len(packed),-1,1,0,0,packed)
    imp(C.byref(r),len(rev),-1,1,0,0,rev)
    mul(C.byref(prod),C.byref(a),C.byref(a))
    mul(C.byref(prod),C.byref(prod),C.byref(r))
    vals=[]
    for e in (n-1,2*n-1):
        div2(C.byref(shift),C.byref(prod),40*e)
        vals.append(get(C.byref(shift)) & ((1<<40)-1))
    s=4*sum(vals)-2*sum(digits)**2
    for z in (a,r,prod,shift): clear(C.byref(z))
    return {'p':p,'g':g,'S':s,'margin':s-3*p,'word_s':tword-start,'total_s':time.perf_counter()-start}

if __name__ == '__main__':
    import json
    print(json.dumps([calc(p) for p in [7,11,233,3119,3121,10007,99991]],indent=2))
