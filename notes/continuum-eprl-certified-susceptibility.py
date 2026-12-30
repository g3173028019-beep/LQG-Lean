"""Directed fixed-point enclosure of the physical four-cell EPRL Hessian.
All entries, differential jets and the inverse certificate use integer arithmetic.
Double precision only proposes discrete coordinate charts and a preconditioner.
Run with OPENBLAS_NUM_THREADS=1. No external data, downloads or full build.
"""
from fractions import Fraction as F
from math import isqrt
from itertools import combinations
from pathlib import Path
import numpy as np, runpy
P=178; Q=1<<P
def updiv(n,d):return -((-int(n))//int(d))
def mx(a):return int(np.max(np.abs(a)))
def ar(a):return np.asarray(a,dtype=object)
class B:
 """Each Re/Im box is centered on a fixed-point integer and has uniform radius r."""
 __slots__=('r','a','b','size')
 def __init__(self,a,b,r=0):
  self.a=ar(a);self.b=ar(b);self.r=int(r);self.size=mx(self.a)+mx(self.b)
 def conj(self):return B(self.a,-self.b,self.r)
 def real(self):return B(self.a,0,self.r)
 def __neg__(self):return B(-self.a,-self.b,self.r)
 def __add__(self,o):
  if not isinstance(o,B):o=bx(o)
  return B(self.a+o.a,self.b+o.b,self.r+o.r)
 __radd__=__add__
 def __sub__(self,o):return self+(-o)
 def __rsub__(self,o):return (-self)+o
 def prod(self,o,outer=False):
  if not isinstance(o,B):o=bx(o)
  if outer:
   a=self.a.reshape(-1,1);b=self.b.reshape(-1,1)
   c=o.a.reshape(1,-1);d=o.b.reshape(1,-1)
  else:a,b,c,d=self.a,self.b,o.a,o.b
  # Both components are rounded once downward. The box error is bounded
  # by an L1 bound on the midpoint times the square error, plus two products.
  err=updiv(self.size*o.r+o.size*self.r+2*self.r*o.r,Q)
  return B((a*c-b*d)//Q,(a*d+b*c)//Q,err+1)
 def __mul__(self,o):return self.prod(o)
 __rmul__=__mul__
 def inv(self):
  a,b=int(self.a),int(self.b);m=max(abs(a),abs(b))
  assert m>self.r
  den=a*a+b*b
  # |1/z'-1/z| <= 2 r Q/(m(m-r)) in physical units.
  err=updiv(2*self.r*Q*Q,m*(m-self.r))+1
  return B((Q*Q*a)//den,(-Q*Q*b)//den,err)
 def __truediv__(self,o):return self*bx(o).inv()
 def sqrt(self):
  a=int(self.a);assert int(self.b)==0 and a-self.r>0
  lo=isqrt((a-self.r)*Q);hi=isqrt((a+self.r)*Q)+1
  c=(lo+hi)//2;return B(c,0,max(c-lo,hi-c))
def bx(x):
 if isinstance(x,B):return x
 f=F(x);m,rem=divmod(f.numerator*Q,f.denominator)
 return B(m,0,int(rem!=0))
zi=B(0,Q)
one=bx(1);zero=bx(0)
def dot(x,y):return sum((a*b for a,b in zip(x,y)),zero)
def herm(x,y):return dot([a.conj() for a in x],y)
def sub(x,y):return [a-b for a,b in zip(x,y)]
def cross(a,b):return [a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3] for i in range(3)]
def det(A):
 if len(A)==2:return A[0][0]*A[1][1]-A[0][1]*A[1][0]
 if len(A)==3:return dot(A[0],cross(A[1],A[2]))
 return sum(((-1)**i*x*det([r[:i]+r[i+1:]for r in A[1:]]) for i,x in enumerate(A[0])),zero)
def sigma(a):x,y,z=a;return [[z,x-zi*y],[x+zi*y,-z]]
def dagger(A):return [[A[j][i].conj()for j in range(2)]for i in range(2)]
def matvec(A,x):return [dot(row,x) for row in A]
def normalize(x):
 m=herm(x,x).real().sqrt().inv();return [w*m for w in x]
def perp(z):return [-z[1].conj(),z[0].conj()]
def chooseSpin(n,pick):
 x,y,z=n
 return normalize([one+z,x+zi*y] if pick==0 else [x-zi*y,one-z])
def linSolve3(U,y):
 a=det(U);ai=a.inv()
 return [det([[y[i] if q==j else U[i][q] for q in range(3)] for i in range(3)])*ai for j in range(3)]
def certifiedGeom(d,wire):
 d=F(d);r=F
 X=[[0,0,0,0],[0,0,1,0],[0,0,0,d],[d/64,1,r(1,4),d/3],
   [d/64,-1,r(1,3),d/5],[-d/64,-1,r(2,3),d/2],[-d/64,1,r(3,4),2*d/7]]
 X=[[bx(q) for q in p] for p in X];Ff=lambda x,n:list(combinations(x,n))
 cells,internal,_,_,_,fn,_,pp=wire
 sgn=lambda b:1 if int(b.a)>b.r else (-1 if int(b.a)<-b.r else 0)
 C={v:sgn(det([sub(X[t],X[v[0]])for t in v[1:]]))for v in cells}
 assert 0 not in C.values()
 facets=sorted({e for v in cells for e in Ff(v,4)})
 G={};ns={};state={};area={};rays={};poles={}
 for e in facets:
  U=[sub(X[t],X[e[0]]) for t in e[1:]]
  vel=linSolve3([u[1:] for u in U],[u[0]for u in U])
  gam=(one-dot(vel,vel)).real().sqrt().inv()
  D=(2*(one+gam)).real().sqrt().inv()
  S=sigma(vel);G[e]=[[(gam*S[i][j]+(one+gam if i==j else zero))*D for j in range(2)]for i in range(2)]
  for f in Ff(e,3):
   U=[sub(X[t],X[f[0]])for t in f[1:]]
   vfactor=gam/(gam+one)
   rest=[[u[i+1]-vfactor*u[0]*vel[i] for i in range(3)]for u in U]
   N=cross(*rest);norm=dot(N,N).real().sqrt()
   if f not in area:area[f]=norm*bx(F(1,2))
   else:assert abs(int((area[f]*2-norm).a))<=(area[f]*2-norm).r
   ns[e,f]=[w/norm for w in N]
   pick=int(fn[e,f][2]<0)
   state[e,f]=chooseSpin(ns[e,f],pick)
 def inc(a,b):return (-1)**next(i for i,x in enumerate(a) if x not in b)
 for v in cells:
  for f in Ff(v,3):
   es,et=[e for e in Ff(v,4) if set(f)<=set(e)]
   if C[v]*inc(v,es)*inc(es,f)<0:es,et=et,es
   assert (es,et)==pp[v,f]
   g=G[es];# g is Hermitian of determinant one.
   ig=[[g[1][1],-g[0][1]],[-g[1][0],g[0][0]]]
   rays[v,f]=normalize(matvec(dagger(ig),state[es,f]))
   poles[v,f]=(es,et)
 return cells,internal,G,state,area,ns,rays,poles
class J:
 def __init__(self,v,g,H):self.v,self.g,self.H=v,g,H
 def conj(self):return J(self.v.conj(),self.g.conj(),self.H.conj())
 def __add__(self,o):
  if isinstance(o,J):return J(self.v+o.v,self.g+o.g,self.H+o.H)
  return J(self.v+bx(o),self.g,self.H)
 __radd__=__add__
 def __neg__(self):return J(-self.v,-self.g,-self.H)
 def __sub__(self,o):return self+(-o)
 def __rsub__(self,o):return (-self)+o
 def __mul__(self,o):
  if isinstance(o,J):
   return J(self.v*o.v,self.g*o.v+o.g*self.v,self.H*o.v+o.H*self.v+
            self.g.prod(o.g,True)+o.g.prod(self.g,True))
  o=bx(o);return J(self.v*o,self.g*o,self.H*o)
 __rmul__=__mul__
 def logjet(self):
  # Log constants never enter H. First derivative = dv/v and second
  # = Hess(v)/v − (dv/v)⊗(dv/v); no transcendental interval is needed.
  inv=self.v.inv();gr=self.g*inv
  return J(zero,gr,self.H*inv-gr.prod(gr,True))
def assemble(d,gamma,wire):
 cells,internal,G,state,area,normals,rays,poles=certifiedGeom(d,wire)
 pos=0;gr={};fr={};nm={};FF=lambda a,n:list(combinations(a,n))
 def new(n):
  nonlocal pos
  out=list(range(pos,pos+n));pos+=n;return out
 for v in cells:
  fixed=next(e for e in FF(v,4) if e not in internal)
  for e in FF(v,4):gr[v,e]=new(6) if e!=fixed else []
  for f in FF(v,3):fr[v,f]=new(2)
 for e in internal:
  ff=FF(e,3);nn=normals[e,ff[0]];w=state[e,ff[1]]
  dr=herm(perp(w),matvec(sigma(nn),w))*(-zi)*F(1,2)
  killed=int(abs(int(dr.b))>abs(int(dr.a)))
  assert max(abs(int(dr.a)),abs(int(dr.b)))>dr.r
  for i,f in enumerate(ff):
   if i==0:nm[e,f]=[None,None]
   elif i==1:
    val=new(1)[0];nm[e,f]=[None if j==killed else val for j in range(2)]
   else:nm[e,f]=new(2)
 assert pos==196;h=pos;N=pos+1
 A=np.zeros((N,N),dtype=object);Bi=A.copy();RR=A.copy()
 def put(rows,cols,b):
  ix=np.ix_(rows,cols);A[ix]+=b.a;Bi[ix]+=b.b;RR[ix]+=b.r
 g=bx(gamma)
 for v in cells:
  for f in FF(v,3):
   es,et=poles[v,f];eN=nm.get((es,f),[None,None]);tN=nm.get((et,f),[None,None])
   ids=gr[v,es]+gr[v,et]+fr[v,f]+[u for u in eN+tN if u is not None]
   n=len(ids);g0=B(np.zeros(n,dtype=object),np.zeros(n,dtype=object))
   H0=B(np.zeros((n,n),dtype=object),np.zeros((n,n),dtype=object))
   eye=np.eye(n,dtype=int).astype(object)*Q
   def K(c):return J(bx(c),g0,H0)
   def X(i):return K(0) if i is None else J(zero,B(eye[ids.index(i)],np.zeros(n,dtype=object)),H0)
   def section(z,ij,unit):
    u,w=X(ij[0]),X(ij[1]);t=u+w*zi
    p=[K(a)+t*b for a,b in zip(z,perp(z))]
    return [a*(1-(u*u+w*w)*F(1,2)) for a in p] if unit else p
   def ip(x,y):return sum((a.conj()*b for a,b in zip(x,y)),K(0))
   z=section(rays[v,f],fr[v,f],False)
   def prep(e):
    p=gr[v,e]
    if p:
     b=[(X(p[j])-X(p[j+3])*zi)*F(1,2) for j in range(3)]
     x,y,u=b;v0=(x*x+y*y+u*u)*F(1,2)
     z1=[z[0]+u*z[0]+(x-y*zi)*z[1]+v0*z[0],
         z[1]+(x+y*zi)*z[0]-u*z[1]+v0*z[1]]
    else:z1=z
    return [sum((a*b for a,b in zip(z1,row)),K(0)) for row in dagger(G[e])]
   U,V=prep(es),prep(et)
   l=section(state[es,f],eN,True);r=section(state[et,f],tN,True)
   ph=ip(U,l).logjet()*2+ip(r,V).logjet()*2
   ph=ph-ip(U,U).logjet()*(one+zi*g)-ip(V,V).logjet()*(one-zi*g)
   put(ids,ids,ph.H*area[f])
   if f==(0,1,2):
    put([h],ids,ph.g)
    globA=ph.g.a.reshape(-1,1);globB=ph.g.b.reshape(-1,1)
    put(ids,[h],B(globA,globB,ph.g.r))
 return A,Bi,RR
def neumann(d=F(1,2),gamma=F(4,3)):
 src=runpy.run_path(str(Path(__file__).with_name('continuum-eprl-complex-spin-hessian.py')))
 wire=src['geom'](float(d));_,candidate,_=src['calc'](float(d),float(gamma),True)
 ar0,ai0,E=assemble(d,gamma,wire)
 n=len(ar0); D=1<<81;S=1<<65;sub=Q//D
 Hr=ar0//sub;Hi=ai0//sub;er=updiv(mx(E),sub)+1
 rev=np.linalg.inv(candidate);quant=lambda x:np.vectorize(lambda u:int(round(u*S)),otypes=[object])(x)
 Rr=quant(rev.real);Ri=quant(rev.imag)
 L=D*S;u=np.eye(n,dtype=int).astype(object)*L-Rr@Hr+Ri@Hi
 v=-(Rr@Hi+Ri@Hr)
 row=lambda a,b:max(sum(abs(int(p))+abs(int(q)) for p,q in zip(r,t))for r,t in zip(a,b))
 delta=F(row(Rr,Ri),S)*F(2*n*er,D)
 rho=F(row(u,v),L)+delta;assert rho<F(1,100000000)
 yr=Rr[:,-1];yi=Ri[:,-1];ymax=F(max(abs(int(a))+abs(int(b))for a,b in zip(yr,yi)),S)
 # Including the first Neumann correction using the midpoint H. The difference
 # from the true first correction is <= delta*ymax and the remaining series
 # is bounded by rho²/(1−rho)*ymax.
 corrR=u@yr-v@yi;corrI=v@yr+u@yi
 yy=F(int(yr[-1]),S)+F(int(corrR[-1]),L*S)
 zz=F(int(yi[-1]),S)+F(int(corrI[-1]),L*S)
 tol=ymax*(delta+rho*rho/(1-rho))
 assert tol<F(1,10**15)
 def brackets(x,tol,pow=10**14):return ((x-tol)*pow).__floor__(),((x+tol)*pow).__ceil__()
 Dbox=brackets(-yy,tol);Qbox=brackets(zz,tol)
 Wbox=brackets(-2*gamma**2*d**2*yy,2*gamma**2*d**2*tol)
 print('n =',n,'input d =',d,'gamma =',gamma)
 print('integer H radius (per component) <=',er,'/',D)
 print('certified Neumann norm <',float(rho),'spin entry error <',float(tol))
 print('outward integer endpoints / 10^14: D',Dbox,'Q',Qbox,'boundary window',Wbox)
 return Dbox,Qbox,Wbox
if __name__=='__main__':neumann()
