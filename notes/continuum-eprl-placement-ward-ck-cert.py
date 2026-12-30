import numpy as np,itertools as it,time,runpy
from math import isqrt
from fractions import Fraction as F
from pathlib import Path
base='notes/continuum-eprl-certified-susceptibility.py'
src=Path(base).read_text().split('def certifiedGeom')[0].replace('P=178','P=256')
exec(src)
src=Path(base).read_text().split('class J:')[1].split('def assemble(')[0]

# Four-variable real analytic Taylor algebra, degree<=2. The complex
# coefficient balls enclose the actual derivatives, not sampled differences.
import itertools
from collections import defaultdict
exps=[(0,0,0,0)]+[tuple(int(i==k)for i in range(4))for k in range(4)]
exps += [tuple(int(k==i)+int(k==j)for k in range(4))for i in range(4)for j in range(i,4)]
idx={s:i for i,s in enumerate(exps)}
pairs2=[(i,j,idx[e])for i,a in enumerate(exps)for j,b in enumerate(exps)if (e:=tuple(x+y for x,y in zip(a,b)))in idx]
def nz(b):return b.size!=0 or b.r!=0
def addB(a,b):return b if a is None else a if b is None else a+b
class T:
 __slots__=('c',)
 def __init__(self,c):
  self.c={i:u for i,u in c.items()if i==0 or nz(u)}
 @property
 def a(self):return self.c[0].a
 @property
 def b(self):return self.c[0].b
 @property
 def r(self):return self.c[0].r
 @property
 def size(self):return max(u.size for u in self.c.values())
 def coeff(self,i):
  a=self.c.get(i)
  if a is not None:return a
  z=np.zeros_like(self.a,dtype=object);return B(z,z)
 def __add__(self,o):
  o=tx(o);return T({i:addB(self.c.get(i),o.c.get(i))for i in self.c.keys()|o.c.keys()})
 __radd__=__add__
 def __neg__(self):return T({i:-z for i,z in self.c.items()})
 def __sub__(self,o):return self+-tx(o)
 def __rsub__(self,o):return tx(o)+(-self)
 def conj(self):return T({i:z.conj()for i,z in self.c.items()})
 def real(self):return T({i:z.real()for i,z in self.c.items()})
 def prod(self,o,outer=False):
  o=tx(o);r={}
  for i,j,k in pairs2:
   a,b=self.c.get(i),o.c.get(j)
   if a is None or b is None:continue
   z=a.prod(b,outer);r[k]=addB(r.get(k),z)
  return T(r)
 def __mul__(self,o):return self.prod(o)
 __rmul__=__mul__
 def inv(self):
  a=self.c;v=a[0].inv();r={0:v}
  for i in range(1,15):
   s=None
   for k,j,l in pairs2:
    if l!=i or k==0 or k not in a or j not in r:continue
    s=addB(s,a[k]*r[j])
   if s is not None:r[i]=-v*s
  return T(r)
 def __truediv__(self,o):return self*tx(o).inv()
 def sqrt(self):
  v=self.c[0].sqrt();den=(v*2).inv();r={0:v}
  for i in range(1,15):
   s=self.c.get(i)
   for k,j,l in pairs2:
    if l!=i or k==0 or j==0 or k not in r or j not in r:continue
    s=addB(s,-r[k]*r[j])
   if s is not None:r[i]=s*den
  return T(r)
 def reshape(self,*s):return T({k:B(v.a.reshape(*s),v.b.reshape(*s),v.r)for k,v in self.c.items()})
def tx(x):
 if isinstance(x,T):return x
 return T({0:bx(x)})
# override geometric constants only; B's primitive coercion bx remains exact.
one,zero,zi=tx(one),tx(zero),tx(zi)
def TT(d):return T({i:B(np.asarray(a,dtype=object),np.asarray(b,dtype=object),r)for i,(a,b,r)in d.items()})

# Sparse/zero blocks in the inner two-jet. These are exact symbolic zeros.
class J:
 def __init__(self,v,g,H):
  self.v=tx(v)
  self.g=None if g is None else tx(g);self.g=None if self.g is not None and self.g.size==0 and all(x.r==0 for x in self.g.c.values())else self.g
  self.H=None if H is None else tx(H);self.H=None if self.H is not None and self.H.size==0 and all(x.r==0 for x in self.H.c.values())else self.H
 @staticmethod
 def add(a,b):return b if a is None else a if b is None else a+b
 @staticmethod
 def mul(a,b):return None if a is None or b is None else a*b
 @staticmethod
 def out(a,b):return None if a is None or b is None else a.prod(b,True)
 def conj(self):return J(self.v.conj(),None if self.g is None else self.g.conj(),None if self.H is None else self.H.conj())
 def __add__(self,o):
  if isinstance(o,J):return J(self.v+o.v,self.add(self.g,o.g),self.add(self.H,o.H))
  return J(self.v+tx(o),self.g,self.H)
 __radd__=__add__
 def __neg__(self):return J(-self.v,None if self.g is None else -self.g,None if self.H is None else -self.H)
 def __sub__(self,o):return self+(-o)
 def __rsub__(self,o):return (-self)+o
 def __mul__(self,o):
  if isinstance(o,J):return J(self.v*o.v,self.add(self.mul(self.g,o.v),self.mul(o.g,self.v)),
     self.add(self.add(self.mul(self.H,o.v),self.mul(o.H,self.v)),self.add(self.out(self.g,o.g),self.out(o.g,self.g))))
  o=tx(o);return J(self.v*o,self.mul(self.g,o),self.mul(self.H,o))
 __rmul__=__mul__
 def logjet(self):
  inv=self.v.inv();gr=self.mul(self.g,inv);hh=self.out(gr,gr)
  return J(zero,gr,self.add(self.mul(self.H,inv),None if hh is None else -hh))

# Extend square root to an analytic real-at-center function on complex input disks.
def bsqrt(self):
 a=int(self.a); assert int(self.b)==0 and a>2*self.r
 c=isqrt(a*Q);low=isqrt((a-2*self.r)*Q)
 return B(c,0,updiv(self.r*Q,low)+2)
B.sqrt=bsqrt
# Conservative L1 row bound; B boxes carry separate Re/Im component radii.
def rownorm(a,b):return int(np.max(np.sum(np.abs(a)+np.abs(b),axis=1)))
def mm(x,y):
 n=x.a.shape[1]
 a,b,c,d=x.a,x.b,y.a,y.b
 err=updiv(n*(x.size*y.r+y.size*x.r+2*x.r*y.r),Q)+1
 return B((a@c-b@d)//Q,(a@d+b@c)//Q,err)
def slab(x,i,j):return B(x.a[np.ix_(i,j)],x.b[np.ix_(i,j)],x.r)
def eye_b(n):return B(np.eye(n,dtype=int).astype(object)*Q,np.zeros((n,n),dtype=object))
def tofloat(x):return x.a.astype(float)/float(Q)+1j*x.b.astype(float)/float(Q)
def approx_b(a):
 S=1<<52
 q=lambda x:np.vectorize(lambda t:int(round(float(t)*S))*(Q//S),otypes=[object])(x)
 return B(q(a.real),q(a.imag))
def precond(A):
 n=len(A.a);R=approx_b(np.linalg.inv(tofloat(A)));E=eye_b(n)-mm(R,A)
 rho=rownorm(E.a,E.b)+2*n*E.r;assert rho<Q//4, ('inverse failed',n,float(F(rho,Q)),A.r)
 return R,E,rho
def solve(A,b,iterations=4,prec=None):
 R,E,rho=precond(A)if prec is None else prec
 base=mm(R,b);v=base
 for _ in range(iterations):v=base+mm(E,v)
 mid=B(v.a,v.b);Jr=mm(R,b-mm(A,mid));err=updiv((Jr.size+2*Jr.r)*Q,Q-rho)
 return B(v.a,v.b,err)
def tr(a):return B(a.a.T,a.b.T,a.r)
def quad_coeff(A,b,iterations):
 # assume exact symmetric A (the holomorphic original Hessian).
 # compute only base and four first derivative stationarity responses.
 prec=precond(A[0]);y0=solve(A[0],b[0],iterations,prec)
 L=[None]+[b[k]-mm(A[k],y0)for k in range(1,5)]
 y=[y0]+[solve(A[0],L[k],iterations,prec)for k in range(1,5)]
 res=[mm(tr(b[0]),y0)]
 for k in range(1,15):
  val=mm(tr(b[k]),y0)+mm(tr(y0),b[k])-mm(tr(y0),mm(A[k],y0))
  if k>=5:
   i,j=[z+1 for z in range(4)for p in range(exps[k][z])]
   val=val+mm(tr(L[i]),y[j])
   if i!=j:val=val+mm(tr(L[j]),y[i])
  res.append(val)
 return res
def schur_coeff(H,front,rest,iterations):
 A=[slab(z,front,front)for z in H];b=[slab(z,front,rest)for z in H]
 v=quad_coeff(A,b,iterations)
 return [slab(z,rest,rest)-w for z,w in zip(H,v)]
comb=lambda a,n:list(it.combinations(a,n))
orders=list(it.permutations(range(4)));cells=[]
for ord in orders:
 v=[0]
 for i in ord:v.append(v[-1]+(1<<i))
 cells.append(tuple(v))
def key(s):return tuple(x-s[0] for x in s)
tetypes=sorted({key(e)for v in cells for e in comb(v,4)});fctypes=sorted({key(f)for v in cells for f in comb(v,3)})
tid={t:i for i,t in enumerate(tetypes)};fid={f:i for i,f in enumerate(fctypes)}
pbits=[tuple(int(bool(b&(1<<i)))for i in range(4))for b in range(16)]
FRAME=[[F(1,2),0,0,0],[F(-16,3),F(16,9),0,0],[F(-80,9),0,F(16,9),0],[F(-112,9),0,0,F(16,9)]]
# exact rational perturbation I+t*u*e0^T; all real analytic coordinates.
def frame(u,t):
 return [[T({0:bx(FRAME[i][j]),i+1:bx(FRAME[0][j])})for j in range(4)]for i in range(4)]
def Xfun(B0,p):return [sum((B0[i][j]*p[j]for j in range(4)),zero)for i in range(4)]
def sgn(a): assert abs(int(a.a))>a.r;return 1 if int(a.a)>0 else -1
def inc(a,b):return (-1)**next(i for i,x in enumerate(a)if x not in b)
def assemble(u,t,iterations):
 B0=frame(u,t);X=[Xfun(B0,p)for p in pbits]
 G={};st={};ns={};areas={};slots={}
 gamma=bx(F(137,500))
 for e in tetypes:
  U=[sub(X[v],X[e[0]])for v in e[1:]]
  vel=linSolve3([r[1:]for r in U],[r[0]for r in U])
  gam=(one-dot(vel,vel)).real().sqrt().inv()
  D=(2*(one+gam)).real().sqrt().inv();S=sigma(vel)
  G[e]=[[(gam*S[i][j]+(one+gam if i==j else zero))*D for j in range(2)]for i in range(2)]
  fs=comb(e,3)
  for f in fs:
   U=[sub(X[v],X[f[0]])for v in f[1:]];w=gam/(gam+one)
   rest=[[a[i+1]-w*a[0]*vel[i]for i in range(3)]for a in U]
   N=cross(*rest);norm=dot(N,N).real().sqrt();kf=key(f)
   if kf in areas:
    delta=areas[kf]*2-norm;assert abs(int(delta.a))<=delta.r
   areas[kf]=norm*F(1,2)
   ns[e,kf]=[a/norm for a in N];st[e,kf]=chooseSpin(ns[e,kf],int(int(ns[e,kf][2].a)<0))
  w=st[e,key(fs[1])];dr=herm(perp(w),matvec(sigma(ns[e,key(fs[0])]),w))*(-zi)*F(1,2)
  killed=int(abs(int(dr.b))>abs(int(dr.a)));assert max(abs(int(dr.b)),abs(int(dr.a)))>dr.r
  ix=5*tid[e]
  for j,f in enumerate(fs):
   k=key(f)
   if j==0:slots[e,k]=[None,None]
   elif j==1:slots[e,k]=[None if q==killed else ix for q in range(2)]
   else:slots[e,k]=[ix+1+2*(j-2),ix+2+2*(j-2)]
 AA=np.zeros((15,350,350),dtype=object);AB=AA.copy();AR=AA.copy()
 for iv,v in enumerate(cells):
  facets=comb(v,4);faces=comb(v,3);C=sgn(det([sub(X[t],X[v[0]])for t in v[1:]]))
  groups={e:([] if i==0 else list(range(6*(i-1),6*i)))for i,e in enumerate(facets)}
  n0=79;A=np.zeros((15,n0,n0),dtype=object);Ai=A.copy();Ar=A.copy()
  def put(rows,cols,b):
   ix=np.ix_(rows,cols)
   for k,z in b.c.items():A[k][ix]+=z.a;Ai[k][ix]+=z.b;Ar[k][ix]+=z.r
  shape=[a for e in facets for a in range(5*tid[key(e)],5*tid[key(e)]+5)];assert len(set(shape))==25
  shidx={a:44+i for i,a in enumerate(shape)}
  for ifc,f in enumerate(faces):
   kf=key(f);s,t=[e for e in facets if set(f)<=set(e)]
   if C*inc(v,s)*inc(s,f)<0:s,t=t,s
   ks,kt=key(s),key(t)
   sn=[None if a is None else shidx[a]for a in slots[ks,kf]];tn=[None if a is None else shidx[a]for a in slots[kt,kf]]
   zr=list(range(24+2*ifc,26+2*ifc));ids=groups[s]+groups[t]+zr+[a for a in sn+tn if a is not None]
   n=len(ids);o=np.zeros(n,dtype=object);oo=np.zeros((n,n),dtype=object)
   g0=tx(B(o,o));H0=tx(B(oo,oo));eye=np.eye(n,dtype=int).astype(object)*Q
   def K(v):return J(tx(v),g0,H0)
   def P(j):return K(0) if j is None else J(zero,B(eye[ids.index(j)],o),H0)
   def sec(a,ix,unit):
    x,y=P(ix[0]),P(ix[1]);z=[K(u)+(x+y*zi)*v for u,v in zip(a,perp(a))]
    return [u*(1-(x*x+y*y)*F(1,2))for u in z]if unit else z
   def ip(a,b):return sum((x.conj()*y for x,y in zip(a,b)),K(0))
   g=G[ks];ig=[[g[1][1],-g[0][1]],[-g[1][0],g[0][0]]]
   ray=normalize(matvec(dagger(ig),st[ks,kf]));z=sec(ray,zr,False)
   def gz(e):
    p=groups[e]
    if p:
     x,y,b=[(P(p[k])-P(p[3+k])*zi)*F(1,2)for k in range(3)];c=(x*x+y*y+b*b)*F(1,2)
     zz=[z[0]+b*z[0]+(x-y*zi)*z[1]+c*z[0],z[1]+(x+y*zi)*z[0]-b*z[1]+c*z[1]]
    else:zz=z
    return [sum((w*a for w,a in zip(zz,row)),K(0)) for row in dagger(G[key(e)])]
   U,V=gz(s),gz(t);p,q=sec(st[ks,kf],sn,True),sec(st[kt,kf],tn,True)
   zf=ip(U,p).logjet()*2+ip(q,V).logjet()*2-ip(U,U).logjet()*(one+zi*gamma)-ip(V,V).logjet()*(one-zi*gamma)
   put(ids,ids,zf.H*areas[kf]);j=69+ifc;put([j],ids,zf.g);put(ids,[j],zf.g.reshape(-1,1))
  Qb=[B(A[k],Ai[k],mx(Ar[k]))for k in range(15)];front=list(range(44));rest=list(range(44,79))
  rr=schur_coeff(Qb,front,rest,iterations)
  js=shape+[300+fid[key(f)]for f in faces];ix=np.ix_(js,js)
  for k,z in enumerate(rr):AA[k][ix]+=z.a;AB[k][ix]+=z.b;AR[k][ix]+=z.r
  if iv%6==5:print('cells',iv+1,'Qerr',float(F(max(mx(AR[k])for k in range(15)),Q)),flush=True)
 return [B(AA[k],AB[k],mx(AR[k]))for k in range(15)], B0
# independent curvature source using exact cofactor normals and full oriented star.
from functools import lru_cache
stars=[]
for pt in it.product((-1,0),repeat=4):
 for w in orders:
  p=pt;vs=[p]
  for i in w:p=tuple(x+(k==i)for k,x in enumerate(p));vs.append(p)
  if (0,0,0,0) in vs:stars.append(frozenset(vs))
origin=(0,0,0,0);pairs=comb(range(4),2);Rv=[-2,1,1,-1,-1,2];eta=[-1,1,1,1]
LC={p:(-1)**sum(p[i]>p[j]for i in range(4)for j in range(i+1,4))for p in orders}
def md(x,y):return sum((a*b*e for a,b,e in zip(x,y,eta)),zero)
def bsource(B0):
 @lru_cache(None)
 def X(p):return Xfun(B0,p)
 def curv(x,y):
  z=[x[i]*y[j]-x[j]*y[i]for i,j in pairs];return sum((u*u*(-r*F(1,3))for u,r in zip(z,Rv)),zero)
 @lru_cache(None)
 def metric(si):
  p,*vv=sorted(si);Y=[sub(X(q),X(p))for q in vv] # rows: edge vectors
  # inverse by adjugate
  d=det(Y).inv()
  inv=[[det([[Y[k][l]for l in range(4)if l!=i]for k in range(4)if k!=j])*((-1)**(i+j))*d for j in range(4)]for i in range(4)]
  gr=[[(curv(X(p),X(a))+curv(X(p),X(b))-curv(X(a),X(b)))*F(1,2)for b in vv]for a in vv]
  tmp=[[sum((gr[i][k]*inv[j][k]for k in range(4)),zero)for j in range(4)]for i in range(4)]
  return [[sum((inv[i][k]*tmp[k][j]for k in range(4)),zero)for j in range(4)]for i in range(4)]
 @lru_cache(None)
 def normal(tt):
  p,*vv=sorted(tt);Y=[sub(X(q),X(p))for q in vv]
  return [det([[Y[k][l]for l in range(4)if l!=i]for k in range(3)])*((-1)**i*eta[i])for i in range(4)]
 out=[]
 for kf in fctypes:
  _,a,b=kf;yy,zz=pbits[a],pbits[b];f=frozenset((origin,yy,zz));u,v=X(yy),X(zz)
  ix=[i for i,s in enumerate(stars)if f<=s];k,l=sorted(stars[ix[0]]-f)
  def orient(a,b):return sgn(det([u,v,X(a),X(b)]))
  if orient(k,l)<0:k,l=l,k
  seq=ix[:1]
  while len(seq)<len(ix):
   nxt,=[i for i in ix if i not in seq and l in stars[i]]
   k,l=l,next(p for p in stars[nxt]-f if p!=l);assert orient(k,l)>0;seq.append(nxt)
  K=[[sum((u[k]*v[l]*LC.get((i,j,k,l),0)*eta[i]for k in range(4)for l in range(4)),zero)for j in range(4)]for i in range(4)]
  a2=md(u,u)*md(v,v)-md(u,v)*md(u,v);total=zero
  for j,i in enumerate(seq):
   t1=stars[i]&stars[seq[j-1]];t2=stars[i]&stars[seq[(j+1)%len(seq)]]
   p1,p2=normal(t1),normal(t2);aa=-md(p1,p1);bb=-md(p2,p2);cc=-md(p1,p2)
   den=md(p2,matvec(K,p1));d=den.inv()
   A=metric(stars[i]);tot=zero
   for k in range(4):
    for l in range(4):
     w=(-p1[k]*p2[l]-p2[k]*p1[l]+cc*(p1[k]*p1[l]/aa+p2[k]*p2[l]/bb))*F(1,2)*d
     tot+=w*A[k][l]
   total+=tot
  out.append(total*a2.real().sqrt())
 return out
def Wb(iterations=4):
 stime=time.time();Qs,B0=assemble(None,None,iterations)
 print('assembled time',time.time()-stime,flush=True)
 d=bsource(B0);dd=[zero]*300+d
 pin=[300+fid[key(f)]for f in comb(cells[0],3)];keep=[i for i in range(350)if i not in pin]
 As=[slab(Qb,keep,keep)for Qb in Qs]
 bs=[]
 for k in range(15):
  x=[dd[i].coeff(k)for i in keep]
  bs.append(B(np.array([[int(z.a)]for z in x],dtype=object),np.array([[int(z.b)]for z in x],dtype=object),max(z.r for z in x)))
 ws=[v.real()*F(-137**2,2*500**2)for v in quad_coeff(As,bs,iterations)]
 H=np.zeros((4,4),dtype=object);errs=np.zeros((4,4),dtype=object)
 for k in range(5,15):
  i,j=[z for z in range(4)for p in range(exps[k][z])]
  v=ws[k]*(2 if i==j else 1);H[i,j]=H[j,i]=int(v.a[0,0]);errs[i,j]=errs[j,i]=v.r
 print('W',float(F(int(ws[0].a[0,0]),Q)),'error',float(F(ws[0].r,Q)),flush=True)
 print('H',H.astype(float)/float(Q),'radius',errs.astype(float)/float(Q),flush=True)
 # determinant using directed fixedpoint intervals and exact sign.
 H0=[[B(H[i,j],0,errs[i,j])for j in range(4)]for i in range(4)]
 # Existing det helper closes over zero (T). Use primitive determinant.
 def db(a):
  if len(a)==1:return a[0][0]
  return sum((x*db([r[:i]+r[i+1:]for r in a[1:]])*((-1)**i)for i,x in enumerate(a[0])),bx(0))
 dv=db(H0);assert abs(int(dv.a))>dv.r
 print('certified det >0'if int(dv.a)>0 else 'certified det <0',
       float(F(int(dv.a),Q)),float(F(dv.r,Q)),'seconds',time.time()-stime,flush=True)
if __name__=='__main__': Wb(4)
