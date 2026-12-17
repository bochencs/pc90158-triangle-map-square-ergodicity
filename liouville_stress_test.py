"""Numerical and continuum operator diagnostics for PC-90158.

Evaluates time averages at rational controls and a true Liouville irrational kick,
Ulam and Fourier compressions of T_alpha^2, and discontinuous continuum checks of
Lemmas 1-4. Run with `python3 -B liouville_stress_test.py`.
"""
import os
for name in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','VECLIB_MAXIMUM_THREADS','MKL_NUM_THREADS'):
    os.environ[name]='1'
from fractions import Fraction as F
from math import pi, sin, sqrt, floor, ceil
from itertools import combinations
import numpy as np
from scipy.linalg import eigvals

half=F(1,2)
dyad=half+F(1,2**9)+F(1,2**22)
# Liouville number L uses this prefix plus 2^-3025, 2^-(3025^2), ...
prefix=dyad+F(1,2**33)+F(1,2**55)
cases={'half':half,'dyad':dyad,'L':prefix}
def orbits():
    # q odd, p=2 mod 4 on this grid. q stays odd, p=2 mod 4, also
    # for the two rational controls. The omitted tail cannot cross a cut.
    M=1<<60
    size=512
    rng=np.random.default_rng(90158)
    q0=2*rng.integers(M//2,size=size,dtype=np.int64)+1
    p0=4*rng.integers(M//4,size=size,dtype=np.int64)+2
    qs=np.tile(q0,(3,1))
    ps=np.tile(p0,(3,1))
    a=np.array([int(x*M) for x in cases.values()],dtype=np.int64)[:,None]
    assert all(int(x*M)==x*M for x in cases.values())
    limits=[2**b for b in (8,12,16,19)]
    assert (2*limits[-1]+1)**2*2**60<2**3024
    print('RMS of per-orbit square-step averages, 512 shared starts, seed 90158')
    print('case length theta(q) theta(p) theta(64p) theta(2^21 p) theta(2^29 p)')
    totals=np.zeros((3,5,size),dtype=np.int64)
    for i in range(1,limits[-1]+1):
        totals[:,0]+=(qs>>59)
        for j,k in enumerate((0,6,21,29),1):
            totals[:,j]+=((ps>>(59-k))&1)
        for _ in range(2):
            ps=(ps+np.where(qs<(M//2),a,-a))&(M-1)
            qs=(qs+ps)&(M-1)
        if i in limits:
            rms=np.sqrt(np.mean((1-2*totals/i)**2,axis=2))
            assert np.all(rms[0,1:]==1) and np.all(rms[1,3:]==1)
            for label,row in zip(cases,rms):
                print(label,i,*('%.8f'%x for x in row),flush=True)

def transition_weights(D,alpha):
    # Exact Ulam areas for the two-step map in one pass. In grid units
    # write q=i+x, p=j+y. r=floor(a+x+y) fixes the sign at q'. Then
    # p''=j+a+b+y, q''=i+2j+2a+b+x+2y. No projection between iterates.
    weights={}
    for s in (-1,1):
        a=s*alpha*D
        for v in (-1,1):
            b=v*alpha*D
            for r in range(floor(a),floor(a)+3):
                for h in range(floor(a+b),floor(a+b)+2):
                    lo=max(F(0),h-a-b)
                    hi=min(F(1),h+1-a-b)
                    if hi<=lo: continue
                    for l in range(floor(2*a+b),floor(2*a+b)+4):
                        lower=[(F(0),0),(r-a,-1),(l-2*a-b,-2)]
                        upper=[(c+1,m) for c,m in lower]
                        def width(y):
                            return max(0,min(c+m*y for c,m in upper)-max(c+m*y for c,m in lower))
                        breaks={lo,hi}
                        for (c,m),(e,n) in combinations(lower+upper,2):
                            if n!=m:
                                y=(c-e)/(n-m)
                                if lo<y<hi: breaks.add(y)
                        z=sorted(breaks)
                        area=sum((y-x)*(width(x)+width(y))/2 for x,y in zip(z,z[1:]))
                        if area>0:
                            weights.setdefault((s,v,r),[]).append((h,l,area))
    return weights

def ulam():
    print('Direct T^2 Ulam: D case max row/col error multiplicity near 1 gap 1-|z2|')
    for D in (8,16,24,32):
        sign=lambda i: 1 if i%D<D//2 else -1
        for label,alpha in cases.items():
            matrix=np.zeros((D*D,D*D))
            w=transition_weights(D,alpha)
            for i in range(D):
                for j in range(D):
                    for (s,v,r),entries in w.items():
                        if s!=sign(i) or v!=sign(i+j+r): continue
                        for h,l,area in entries:
                            matrix[i*D+j,((i+2*j+l)%D)*D+(j+h)%D]+=float(area)
            err=max(abs(matrix.sum(axis=u)-1).max() for u in (0,1))
            assert err<2e-14 and matrix.min()>=0
            ev=eigvals(matrix,overwrite_a=True)
            mult=np.sum(abs(ev-1)<1e-9)
            gap=1-np.sort(abs(ev))[-2]
            assert mult>0 and gap>=-1e-10
            if label=='half': assert mult>=D and abs(gap)<1e-10
            print(D,label,'%.2g'%err,mult,'%.10g'%gap,flush=True)

def galerkin():
    # Project U^2 directly, using variables u=q, v=q'. Then
    # p=v-u-alpha*theta(u), p''=v-u+alpha*theta(v), q''=v+p''.
    print('U^2 Fourier compression: K case multiplicity near 1 gap 1-|z2|')
    for K in (4,8,12,16):
        k,n=np.indices((2*K+1,2*K+1)).reshape(2,-1)-K
        l,h=k[:,None],n[:,None]
        origin=np.flatnonzero((k==0)&(n==0))[0]
        for label,alpha in cases.items():
            def I(r,m):
                arg=2*pi*(float(alpha-half)*m)
                sign=1-2*(m%2)
                return sign*np.where(r==0,np.cos(arg),np.where(r%2,-2*np.sin(arg)/(pi*np.where(r==0,1,r)),0))
            mat=I(h-l-k-n,h)*I(2*k+n-h,k+n)
            assert mat[origin,origin]==1 and np.sum(abs(mat[origin]))==np.sum(abs(mat[:,origin]))==1
            assert np.max(np.sum(mat**2,axis=0))<1+1e-12
            ev=eigvals(mat,overwrite_a=True)
            mult=np.sum(abs(ev-1)<1e-9)
            gap=1-np.sort(abs(ev))[-2]
            assert mult>0 and gap>=-1e-10
            if label=='half': assert mult==2*K+1 and abs(gap)<1e-10
            print(K,label,mult,'%.10g'%gap,flush=True)

def modes():
    print('Fourier residual ||(U^2-I)e_{0,n}||, columns half, dyad, L')
    for n in [1,256,2**21,2**32,2**54]:
        row=[]
        for label,alpha in cases.items():
            x=(2*n*alpha)%1
            y=min(x,1-x)
            if not y and label=='L':
                row.append('positive<2^'+str(n.bit_length()-1+4-3024))
            else:
                row.append('%.9g'%(sqrt(2)*sin(pi*float(y))))
        print(n,*row)

def rect():
    """Continuum Fourier coefficients for indicators on a single kick half.
    No frequency wraps. Use P_m-P_(H+1) for a finite band identity, and
    independently sum the actual lower threshold over all its crossings
    at |k|<=K. Check the upper correction explicitly.
    """
    eps=1/64
    K,H=384,768
    def coef(n,u,v):
        return (v-u)*np.sinc(n*(v-u))*np.exp(-1j*pi*(u+v)*n)
    def prod(x,y):
        return np.sum((x.conj()*y).real)
    k=np.arange(-K,K+1)[:,None]
    # Both inputs are rectangular indicators, x distinct from g.
    def g(n):
        return coef(k,0.105,0.389)*coef(n,0.083,0.382)
    def x(n):
        return coef(k,0.251,0.424)*coef(n,0.124,0.414)
    A=np.sinc(2*eps*k)
    R=(np.exp(2j*pi*k*eps)-np.exp(-2j*pi*k*eps))/(4j*pi)
    assert np.max(abs(R-eps*k*A))<5e-16
    # Sg and Wg have disjoint p-support because J and J ± alpha are disjoint.
    nl=sqrt(2*0.284*0.299)
    nr=sqrt(4*eps*0.299)/(4*pi)
    print('Rectangle: case m E_K E_(H+1),K Q_K(x,Ag) transfer bound_ratio max_abs_error')
    def form(m):
        # Full crossing range with NO truncation in n for these k.
        n=np.arange(m-K,m+K)[None,:]
        c=k*(((n+k)>=m).astype(int)-(n>=m).astype(int))
        assert np.array_equal(c.sum(axis=1),k[:,0]**2)
        ag=A*g(n)
        return np.array([prod(c*ag,ag),prod(c*x(n),ag)])
    top=form(H+1)
    for m in (-3,0,4):
        bottom=form(m)
        n=np.arange(m,H+1)[None,:]
        sg=g(n-k)
        ag=A*g(n)
        rg=R*g(n)
        srg=R*sg
        for label,alpha in cases.items():
            # W acts with the plus sign on the entire shifted support.
            w=np.exp(0.71j-2j*pi*float(alpha)*n)
            wg=w*g(n)
            lg=sg-wg
            left=prod(A*wg,R*lg)
            right=prod(w*rg,A*lg)
            energy=prod(A*lg,srg)+right
            e8=prod(A*sg,srg)-prod(ag,rg)
            mix8=prod(x(n-k),srg)-prod(x(n),rg)
            mixW=prod(x(n-k),srg)-prod(w*x(n),w*rg)
            err=max(abs(left-right),abs(e8-energy),abs(mixW-mix8),
                    *abs(np.array([energy,mix8])/eps-(bottom-top)))
            ratio=eps*bottom[0]/(2*nr*nl)
            assert 0<ratio<1 and err<5e-12 and abs(left)>1e-7 and abs(bottom[1])>1e-6
            print(label,m,*('%.9g'%y for y in (bottom[0],top[0],bottom[1],left,ratio,err)))

def cuts():
    # Grid points include both cuts, the strip boundaries, and the wrap at zero.
    # All p-shifts of these indicators are evaluated directly.
    D=512
    q=np.arange(D)[:,None]/D
    p=np.arange(128)[None,:]/128
    eps=7/D
    def dist(q): return abs(((q+.25)%.5)-.25)
    def theta(q): return np.where(q%1<.5,1,-1)
    for label,a in cases.items():
        alpha=float(a)
        def calc(clear):
            def g(x,y): return ((dist(x)>2*eps) if clear else True)*((y%1)<0.25)
            dif=[]
            for j in range(-7,8):
                x=q+j/D
                dif.append(g(x,p-alpha*theta(q)).astype(float)-g(x,p-alpha*theta(x)))
            dif=np.array(dif)
            return [abs(dif).max(),abs(dif.mean(axis=0)).max(),abs((dif[-1]-dif[0])/(4j*pi)).max()]
        good,bad=calc(True),calc(False)
        assert max(good)==0 and (label=='half' or min(bad)>0)
        print('Cuts',label,'[shift,average,difference] cleared',np.round(good,7),'uncleared',np.round(bad,7))

def windows(hit,f,N,lam):
    # Rows are iterates 1-N,...,N. A window starting at any j
    # from 1-N to 1 needs N forward hits. Compute g at 0 and 1
    # separately and compare the endpoints from the discarded part.
    running=np.zeros_like(hit[0],dtype=int)
    starts=[]
    for j,row in enumerate(hit):
        running+=row
        if j>=N: running-=hit[j-N]
        if j>=N-1: starts.append(running>0)
    def g(i):
        return sum(lam**j*f[N-1+i-j]*(~starts[N-1+i-j]) for j in range(N))
    val=g(0)
    res=g(1)-lam*val
    end=-(f[N]*starts[N])+lam**N*f[0]*starts[0]
    assert np.array_equal(res,end) and np.all(val[hit[N-1]]==0)
    return val/N,res/N,starts[N-1]

def norm(x):
    return sqrt(np.mean(abs(x)**2))

def segment_samples():
    # The half, dyad use actual discontinuous f. For L use f=1,
    # hence a=1_G is discontinuous. All cut/sign decisions use integers.
    M=1<<60
    rng=np.random.default_rng(91725)
    size=131072
    q0=2*rng.integers(M//2,size=size,dtype=np.int64)+1
    p0=4*rng.integers(M//4,size=size,dtype=np.int64)+2
    print('Sampled segments: case sign j N mu_bad ||g-f|| t||Lg||/(8eps)')
    for label,alpha in list(cases.items())+[("3/8",F(3,8))]:
        a=int(M*alpha)
        for lam in ([-1] if label=='3/8' else ([1,-1] if label!='L' else [1])):
            for j,D in ([(7,768)] if label=='3/8' else [(5,256),(9,1024),(13,4096)]):
                t=1/j
                eps=1/D
                N=ceil(F(D,j*j))
                q,p=q0,p0
                for _ in range(N-1):
                    q=(q-p)&(M-1)
                    p=(p-np.where(q<M//2,a,-a))&(M-1)
                hit=[]
                f=[]
                for l in range(1-N,N+1):
                    if l==0: assert np.array_equal(q,q0) and np.array_equal(p,p0)
                    hit.append(abs(((q+M//4)%(M//2))-M//4)<=(2*M)//D)
                    b={'half':1,'3/8':3}.get(label,22)
                    if label=='L':
                        f.append(np.ones_like(p,dtype=np.int8))
                    elif lam==1:
                        f.append((1-((p>>(59-b))&1)).astype(np.int8))
                    else:
                        f.append((1-2*((p>>(60-b))&1)).astype(np.int8))
                    if l>1-N: assert np.array_equal(f[-1],lam*f[-2])
                    p=(p+np.where(q<M//2,a,-a))&(M-1)
                    q=(q+p)&(M-1)
                g,res,bad=windows(hit,f,N,lam)
                delta=norm(g-f[N-1])
                ratio=t*norm(res)/(8*eps)
                # Only diagnostics on this sample. The union bound is an integral.
                assert 0<ratio<=1 and 0<delta<=4*t and bad.mean()<=16*t*t
                print(label,lam,j,N,*('%.8g'%v for v in (bad.mean(),delta,ratio)))

def grid():
    # Exact permutation dynamics on cell centers. Use these g values also
    # as a separate rectangular step function g* for a continuum check.
    # q centers are (i+1/2)/D, p centers j/D. W sends cells to cells.
    print('Grid and step function: a/b sign D N ||g-f|| scaled_grid_res scaled_step_res ||Rg|| E0 max_E max_ratio max_abs_Q')
    for a,b,lam in [(1,3,1),(3,8,-1),(1,2,1)]:
        for D,j in [(384,5),(768,6),(1536,7)]:
            t=1/j
            width=2
            eps=width/D
            N=ceil(F(D,width*j*j))
            i=np.arange(D,dtype=np.int32)[:,None]
            p=np.arange(D,dtype=np.int32)[None,:]
            jump=np.where(i<D//2,1,-1)*(a*D//b)
            U=lambda x:x[(i+p+jump)%D,(p+jump)%D]
            inv=lambda x:x[(i-p)%D,(p-jump[(i-p)%D,0])%D]
            f=((p*b%D)<D//2).astype(np.int16) if lam==1 else 1-2*((p*b//D)%2)
            f=np.broadcast_to(f,(D,D))
            assert np.array_equal(U(f),lam*f)
            B=np.broadcast_to(abs((2*i+1+D//2)%D-D//2)<=4*width,(D,D))
            assert B.mean()==8*eps
            bad=B.copy()
            for _ in range(1,N): bad=B|U(bad)
            assert bad.mean()<=8*eps*N+1e-14
            keep=f*(~bad)
            gs=keep
            d=-f*bad
            dlast=d
            for _ in range(1,N):
                gs=keep+lam*inv(gs)
                dlast=inv(dlast)
            assert np.all(gs[B]==0) and np.array_equal(U(gs)-lam*gs,U(d)-lam**N*dlast)
            g=gs/N
            diff=norm(g-f)
            rgrid=t*norm(U(g)-lam*g)/(8*eps)
            assert diff<=norm(d)+1e-13 and norm(d)<=4*t and rgrid<=1
            # Integrate the residual of g* exactly up to floating arithmetic.
            # x in [0,1), y in [-1/2,1/2) implies floor(x+y)=-1,0,1
            # with respective areas 1/8, 3/4, 1/8. Compare Sg* and Wg*.
            wg=lam*g[i,(p-jump)%D]
            nl=sqrt(sum(w*norm(g[(i+p+r)%D,p]-wg)**2 for r,w in ((-1,.125),(0,.75),(1,.125))))
            nr=norm(np.roll(g,-width,axis=0)-np.roll(g,width,axis=0))/(4*pi)
            # The cell extension is NOT a continuum C_N. Lemma 3 only
            # applies to the orbit construction. Keep its (sometimes >1)
            # interpolated residual as a negative control.
            assert nl>0 and nr<=5*t
            if (a,b,D)==(3,8,1536): assert t*nl/(8*eps)>1
            # Exact cell Fourier corrections for a finite subsum of E_m(A g*).
            # Every crossing for the retained k is included. No FFT index wrap in c_m.
            K=D//3
            k=np.arange(-K,K+1)[:,None]
            n=np.arange(-K-4,K+5)[None,:]
            def coeff(z):
                return (np.fft.fft2(z,norm='forward')[k%D,n%D]*np.sinc(k/D)*np.sinc(n/D)
                        *np.exp(-1j*pi*k/D))
            ag=np.sinc(2*eps*k)*coeff(g)
            fc=coeff(f)
            E,Q=[],[]
            for m in (0,-3,4):
                c=k*((n+k>=m).astype(int)-(n>=m).astype(int))
                E.append(np.sum(c*abs(ag)**2))
                Q.append(abs(np.sum(c*(fc.conj()*ag).real)))
            ratio=eps*max(E)/(2*nl*nr)
            assert 0<ratio<=1 and 0<min(E)<=max(E)<=80 and max(Q)<1e-12 and max(Q)<=8*t
            print(f'{a}/{b}',lam,D,N,*('%.8g'%v for v in (diff,rgrid,t*nl/(8*eps),nr,E[0],max(E),ratio,max(Q))),flush=True)

def continuum():
    # Actual N=2 continuum C_N 1_G, for f=1. No cell interpolation.
    # Safe set C is the union of two equal intervals. Conditional on the
    # first half sign s, g = C_s(q) (C(q-p) + C(q+p+s*alpha))/2.
    # Split into halves to form Wg, use shear to form Sg independently.
    # K truncates k. All n crossings are summed for the retained k.
    K=1024
    print("Continuum N=2: case eps E0_K max_E_K tail_cap ||Rg||_low ||Lg||_low ratio_upper")
    for label,alpha in cases.items():
        for j in (3,4,5):
            t=1/j
            eps=2*t*t/3
            def C(s,k):
                width=.5-4*eps
                return width*np.sinc(width*k)*np.exp(-2j*pi*(.5-.25*s)*k)
            def full(k): return C(1,k)+C(-1,k)
            def phase(n): return np.exp(2j*pi*float(alpha)*n)
            def part(k,n,s):
                return (C(s,k+n)*full(-n)+C(s,k-n)*phase(s*n)*full(n))/2
            n=np.arange(-K-4,K+5)[None,:]
            E=np.zeros(3)
            r2=lnorm2=0.
            for start in range(-K,K+1,64):
                k=np.arange(start,min(start+64,K+1))[:,None]
                gp,gm=part(k,n,1),part(k,n,-1)
                g=gp+gm
                wg=gp*phase(-n)+gm*phase(n)
                sg=part(k,n-k,1)+part(k,n-k,-1)
                lnorm2+=np.sum(abs(sg-wg)**2)
                r2+=np.sum(abs(np.sin(2*pi*eps*k)/(2*pi)*g)**2)
                w2=abs(np.sinc(2*eps*k)*g)**2
                for idx,m in enumerate([0,-3,4]):
                    c=k*((n+k>=m).astype(int)-(n>=m).astype(int))
                    E[idx]+=np.sum(c*w2)
            # For omitted k, c*a^2 <= 1/(4 pi^2 eps^2 (K+1)); ||g||<=1.
            cap=1/(4*pi*pi*eps**2*(K+1))
            ratio=eps*(max(E)+cap)/(2*sqrt(lnorm2*r2))
            assert 0<ratio<1 and 0<min(E)<=max(E)+cap<80
            print(label,*('%.9g'%v for v in (eps,E[0],max(E),cap,sqrt(r2),sqrt(lnorm2),ratio)),flush=True)

if __name__=='__main__':
    cuts()
    rect()
    segment_samples()
    grid()
    continuum()
    modes()
    ulam()
    galerkin()
    orbits()
    print('PASS: independent diagnostics')
