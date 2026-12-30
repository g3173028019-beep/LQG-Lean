"""Actual coupled Hessian of the coherently glued four-simplex ring, fixed d.
Orientation of each dual face is induced by the consistently oriented simplicial
ball and sorted primal faces. The internal identity is resolved on all four S2
directions, quotienting one common SU(2) per tetrahedron. NumPy only, no training.
Outputs are numerical corroboration; rigorous nonsingularity is a separate proof.
"""
import itertools as it, numpy as np, argparse
from math import sqrt
pa=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex)
I=np.eye(2,dtype=complex)
def sig(x): return np.einsum('i,ijk->jk',x,pa)
def perp(z): return np.array([-z[1].conjugate(),z[0].conjugate()])
def spin(n):
 k=int(np.argmax([1+n[2],1-n[2]]))
 if k==0: x=np.array([1+n[2],n[0]+1j*n[1]])
 else: x=np.array([n[0]-1j*n[1],1-n[2]])
 return x/np.linalg.norm(x)
def triple(x):return tuple(sorted(x))
F=lambda x,n: list(it.combinations(x,n))
def inc(big,small):
 return (-1)**next(i for i,v in enumerate(big) if v not in small)
def geom(d):
 X=np.array([[0,0,0,0],[0,0,1,0],[0,0,0,d],
       [d/64,1,1/4,d/3],[d/64,-1,1/3,d/5],
       [-d/64,-1,2/3,d/2],[-d/64,1,3/4,2*d/7]],float)
 cells=[triple((0,1,2,3+i,3+(i+1)%4)) for i in range(4)]
 center=(0,1,2)
 C={v:np.sign(np.linalg.det(X[list(v[1:])]-X[v[0]])) for v in cells}
 facets=sorted({e for v in cells for e in F(v,4)})
 G={}; state={};area={}; normals={}
 for e in facets:
  U=X[list(e[1:])]-X[e[0]]
  vel=np.linalg.solve(U[:,1:],U[:,0]); gam=1/sqrt(1-vel@vel)
  G[e]=((1+gam)*I+gam*sig(vel))/sqrt(2*(1+gam))
  for f in F(e,3):
   U=X[list(f[1:])]-X[f[0]]
   rest=U[:,1:]-(gam/(gam+1))*np.outer(U[:,0],vel)
   N=np.cross(*rest); norm=np.linalg.norm(N); n=N/norm
   if f in area:assert abs(area[f]-norm/2)<1e-13
   area[f]=norm/2;state[e,f]=spin(n);normals[e,f]=n
 internal=[e for e in facets if set(center).issubset(e)]
 rays={};poles={}
 for v in cells:
  for f in F(v,3):
   e,u=([e for e in F(v,4) if set(f)<=set(e)])
   if C[v]*inc(v,e)*inc(e,f)<0:e,u=u,e
   zs=np.linalg.solve(G[e].conj().T,state[e,f])
   zt=np.linalg.solve(G[u].conj().T,state[u,f])
   for es,us in ((zs,zt),(G[e]@state[e,f],G[u]@state[u,f])):
    es=es/np.linalg.norm(es);us=us/np.linalg.norm(us)
    assert np.linalg.norm(np.outer(es,es.conj())-np.outer(us,us.conj()))<2e-12
   rays[v,f]=zs/np.linalg.norm(zs);poles[v,f]=(e,u)
 return cells,internal,G,state,area,normals,rays,poles
class Jet:
 def __init__(self,val,g,H): self.val,self.g,self.H=val,g,H
 def conj(self):return Jet(np.conj(self.val),self.g.conj(),self.H.conj())
 def __add__(self,z):
  if isinstance(z,Jet):return Jet(self.val+z.val,self.g+z.g,self.H+z.H)
  return Jet(self.val+z,self.g,self.H)
 __radd__=__add__
 def __neg__(self):return Jet(-self.val,-self.g,-self.H)
 def __sub__(self,z):return self+(-z)
 def __rsub__(self,z):return (-self)+z
 def __mul__(self,z):
  if isinstance(z,Jet):
   return Jet(self.val*z.val,self.g*z.val+self.val*z.g,
      self.H*z.val+self.val*z.H+np.outer(self.g,z.g)+np.outer(z.g,self.g))
  return Jet(self.val*z,self.g*z,self.H*z)
 __rmul__=__mul__
 def log(self):
  return Jet(np.log(complex(self.val)),self.g/self.val,
             self.H/self.val-np.outer(self.g,self.g)/self.val**2)
def calc(d,gamma,keep=False):
 cells,internal,G,state,area,normals,rays,poles=geom(d)
 pos=0; gr={};fr={};nm={}
 def new(n):
  nonlocal pos
  out=list(range(pos,pos+n));pos+=n;return out
 for v in cells:
  fixed=next(e for e in F(v,4) if e not in internal)
  for e in F(v,4):gr[v,e]=new(6) if e!=fixed else []
  for f in F(v,3):fr[v,f]=new(2)
 for e in internal:
  ff=F(e,3)
  n=normals[e,ff[0]];w=state[e,ff[1]]
  dr=np.vdot(perp(w),-0.5j*sig(n)@w)
  killed=int(abs(dr.imag)>abs(dr.real))
  assert max(abs(dr.real),abs(dr.imag))>1e-6
  for i,f in enumerate(ff):
   if i==0:nm[e,f]=[None,None]
   elif i==1:
    val=new(1)[0];nm[e,f]=[None if j==killed else val for j in range(2)]
   else:nm[e,f]=new(2)
 assert pos==196
 h=pos
 H=np.zeros((pos+1,pos+1),complex);grad=np.zeros(pos+1,complex)
 for v in cells:
  for f in F(v,3):
   es,et=poles[v,f]; eN=nm.get((es,f),[None,None]);tN=nm.get((et,f),[None,None])
   ids=gr[v,es]+gr[v,et]+fr[v,f]+[u for u in eN+tN if u is not None]
   n=len(ids);g0=np.zeros(n,complex);H0=np.zeros((n,n),complex);eye=np.eye(n)
   def K(c):return Jet(c,g0,H0)
   def X(i):return K(0) if i is None else Jet(0,eye[ids.index(i)],H0)
   def lin(a,x):return [sum(a[i,j]*x[j] for j in range(2)) for i in range(2)]
   def ode(j,t):return [sum(j[i,k]*t[k] for k in range(2)) for i in range(2)]
   def vadd(x,y):return [a+b for a,b in zip(x,y)]
   def prod(x,y):return sum(a.conj()*b for a,b in zip(x,y))
   def section(z,ij,unit):
    u,w=X(ij[0]),X(ij[1])
    v=vadd([K(a) for a in z],[(u+1j*w)*a for a in perp(z)])
    return [t*(1-(u*u+w*w)*0.5) for t in v] if unit else v
   z=section(rays[v,f],fr[v,f],False)
   def prep(e):
    # g=exp[(eta+i theta).sigma/2]g0. Only its two-jet matters.
    pars=gr[v,e]
    if not pars:return lin(G[e].conj().T,z)
    b=[(X(pars[j])-1j*X(pars[3+j]))*0.5 for j in range(3)]
    M=np.empty((2,2),dtype=object)
    for i,j in it.product(range(2),repeat=2):
     M[i,j]=sum(b[q]*pa[q,i,j] for q in range(3))
    # ((b.sigma)^2)=(b.b)Id, also for complex b (not Hermitian square).
    scalar=sum(t*t for t in b)*0.5
    return lin(G[e].conj().T,vadd(vadd(z,ode(M,z)),[scalar*t for t in z]))
   Zs,Zt=prep(es),prep(et)
   ns,nt=section(state[es,f],eN,True),section(state[et,f],tN,True)
   ph=2*prod(Zs,ns).log()+2*prod(nt,Zt).log()
   ph=ph-(1+1j*gamma)*prod(Zs,Zs).log()-(1-1j*gamma)*prod(Zt,Zt).log()
   j=area[f]
   H[np.ix_(ids,ids)]+=j*ph.H;grad[ids]+=j*ph.g
   if f==(0,1,2):
    H[ids,h]+=ph.g;H[h,ids]+=ph.g;grad[h]+=ph.val
 e=np.zeros(pos+1);e[-1]=1
 response=np.linalg.solve(H,e)
 s=np.linalg.svd(H,compute_uv=False);s2=np.linalg.svd(H[:-1,:-1],compute_uv=False)
 C=1/response[-1];A=(H.real+H.real.T)/2
 dissip=(-np.vdot(response,A@response)).real
 out=dict(d=d,gamma=gamma,dim=pos+1,first=np.linalg.norm(grad[:-1],np.inf),
    spinmod=abs(np.exp(grad[-1])-1),smin=s[-1],smax=s[0],sminfixed=s2[-1],
    Amax=np.linalg.eigvalsh(A)[-1],residual=np.linalg.norm(H@response-e,np.inf),
    D=-response[-1].real,Q=response[-1].imag,ReC=C.real,ImC=C.imag,
    dissip=dissip,window=2*gamma**2*d**2*dissip)
 if keep:return out,H,grad
 return out
if __name__=='__main__':
 a=argparse.ArgumentParser();a.add_argument('--d',type=float,default=.5)
 a.add_argument('--gamma',type=float,default=4/3);args=a.parse_args()
 out=calc(args.d,args.gamma)
 for k,v in out.items():print(f'{k}: {v:.16g}')
