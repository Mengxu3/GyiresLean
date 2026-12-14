"""Exact Appendix A reproduction. No floating point and no Lean trust assumptions."""
from math import factorial, prod
from pathlib import Path
from hashlib import sha256
import re, sys
D = 10**8
n = 350

def read_tex(path):
    block = Path(path).read_text().split(r'\label{app:counter-data}',1)[1].split(r'\endhead',1)[1].split(r'\end{longtable}',1)[0]
    items = {}
    for line in block.splitlines():
        row = list(map(int,re.findall(r'-?\d+',line)))
        if not row: continue
        if len(row) % 3: raise ValueError('row width')
        for j in range(0,len(row),3):
            i,r,s = row[j:j+3]
            if i in items: raise ValueError(f'duplicate index {i}')
            items[i] = (r,s)
    if sorted(items) != list(range(1,n+1)): raise ValueError('bad index set')
    return [items[i] for i in range(1,n+1)]

def times(z,w):
    x,y = z
    u,v = w
    return x*u-y*v, x*v+y*u

def norm_sq(b):
    fac = [factorial(k) for k in range(len(b))]
    return sum((x*x+y*y)*fac[j]*fac[-1-j] for j,(x,y) in enumerate(b))

def coeffs(rows):
    b = [(1,0)]
    for a in rows:
        out = [times(a,z) for z in b] + [(0,0)]
        for k,(x,y) in enumerate(b,1):
            u,v = out[k]
            out[k] = (u+D*x,v+D*y)
        b = out
    return b

def quotient(b, a):
    q = [(0,0)] * n
    v = (0,0)
    for k in range(n,0,-1):
        x,y = b[k]
        s,t = times(a,v)
        u,rx = divmod(x-s,D)
        w,ry = divmod(y-t,D)
        if rx or ry: raise ArithmeticError('nonintegral division')
        q[k-1] = v = (u,w)
    if b[0] != times(a,v): raise ArithmeticError('constant term')
    return q

def main():
    table = Path(__file__).with_name('pairs.tsv')
    rows = [tuple(map(int,l.split())) for l in table.read_text().splitlines()]
    if len(rows)!=n or not all(len(s)==2 for s in rows): raise ValueError('table size')
    lean_path=table.parent.parent/'Gyires'/'Data.lean'
    lean_rows=[(int(u),int(v)) for u,v in re.findall(r'^  \((-?\d+), (-?\d+)\),?$', lean_path.read_text(),re.M)]
    if rows != lean_rows: raise ValueError('Lean table mismatch')
    print('Lean array agrees with all 350 TSV rows.')
    if len(sys.argv)>1:
        if rows != read_tex(sys.argv[1]): raise ValueError('source mismatch')
        print('All rows match the supplied LaTeX table.')
        print('LaTeX SHA256',sha256(Path(sys.argv[1]).read_bytes()).hexdigest())
    b = coeffs(rows)
    P = norm_sq(b)
    q = [norm_sq(quotient(b,a)) for a in rows]
    Q = prod(q)
    L = P**(n-1)
    if not (P > 0 and min(q) > 0 and 106*L < Q < 107*L): raise ArithmeticError('certificate failed')
    if (P.bit_length(),Q.bit_length()) != (21072,7353986): raise ArithmeticError('bit lengths')
    print('pairs.tsv SHA256',sha256(table.read_bytes()).hexdigest())
    print('indices',n,'bits(P)',P.bit_length(),'bits(product q)',Q.bit_length())
    print('verified: 106 P^349 < product q < 107 P^349')
    print('floor(10^12 product q / P^349) =',10**12 * Q // L)
    print('All divisions, constant terms, bit lengths and inequalities checked with integers.')

if __name__ == '__main__':
    main()
