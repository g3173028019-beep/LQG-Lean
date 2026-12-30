import Std
/-! Exact formal two-direction jets. These are arithmetic in truncated
commuting indeterminates (first direction ε, second direction η, retaining
εη). This realizes the mixed spinor derivatives used by a Schwinger
two-face measurement, without analytic regularity or symbolic black boxes. -/
namespace LQG.Geometry.FourSpinorJets
open Lean.Grind
set_option maxHeartbeats 1200000
variable {R:Type} [CommRing R]
structure J (R:Type) where
 f:R
 l:R
 r:R
 h:R
def jc (z:R) : J R := ⟨z,0,0,0⟩
def ja (x y:J R) : J R := ⟨x.f+y.f,x.l+y.l,x.r+y.r,x.h+y.h⟩
def js (x y:J R) : J R := ⟨x.f-y.f,x.l-y.l,x.r-y.r,x.h-y.h⟩
def jm (x y:J R) : J R :=
  ⟨x.f*y.f,x.l*y.f+x.f*y.l,x.r*y.f+x.f*y.r,x.h*y.f+x.l*y.r+x.r*y.l+x.f*y.h⟩

/-- Partial derivatives in the two invariant coordinates u,v; Hessian
entries are ordinary derivatives, not divided derivatives. -/
structure B (R:Type) where
 f:R
 u:R
 v:R
 uu:R
 uv:R
 vv:R

def bc (z:R) : B R := ⟨z,0,0,0,0,0⟩
def bu (z:R) : B R := ⟨z,1,0,0,0,0⟩
def bv (z:R) : B R := ⟨z,0,1,0,0,0⟩
def ba (x y:B R) : B R :=
 ⟨x.f+y.f,x.u+y.u,x.v+y.v,x.uu+y.uu,x.uv+y.uv,x.vv+y.vv⟩
def bm (x y:B R) : B R :=
 ⟨x.f*y.f,x.u*y.f+x.f*y.u,x.v*y.f+x.f*y.v,
  x.uu*y.f+2*x.u*y.u+x.f*y.uu,
  x.uv*y.f+x.u*y.v+x.v*y.u+x.f*y.uv,
  x.vv*y.f+2*x.v*y.v+x.f*y.vv⟩
def chain (x:B R) (u v:J R) : J R :=
 ⟨x.f,x.u*u.l+x.v*v.l,x.u*u.r+x.v*v.r,
  x.u*u.h+x.v*v.h+x.uu*u.l*u.r+x.uv*(u.l*v.r+v.l*u.r)+x.vv*v.l*v.r⟩

inductive Poly (R:Type)
 | c (k:R) | u | v | add (x y:Poly R) | mul (x y:Poly R)
def jEval : Poly R→J R→J R→J R
 | .c c,_,_=>jc c | .u,u,_=>u | .v,_,v=>v
 | .add a b,x,y=>ja (jEval a x y) (jEval b x y)
 | .mul a b,x,y=>jm (jEval a x y) (jEval b x y)
def bEval : Poly R→R→R→B R
 | .c c,_,_=>bc c | .u,x,_=>bu x | .v,_,y=>bv y
 | .add a b,x,y=>ba (bEval a x y) (bEval b x y)
 | .mul a b,x,y=>bm (bEval a x y) (bEval b x y)

theorem chain_add (a b:B R) (u v:J R) : chain (ba a b) u v=ja (chain a u v) (chain b u v) := by
 simp only [ba,chain,ja,J.mk.injEq];grind
theorem chain_mul (a b:B R) (u v:J R) : chain (bm a b) u v=jm (chain a u v) (chain b u v) := by
 simp only [bm,chain,jm,J.mk.injEq];grind

theorem jet_chain (f:Poly R) (u v:J R) : jEval f u v = chain (bEval f u.f v.f) u v := by
 induction f with
 | c c=>simp [jEval,bEval,chain,jc,bc];grind
 | u=>cases u;simp [jEval,bEval,chain,bu];grind
 | v=>cases v;simp [jEval,bEval,chain,bv];grind
 | add a b ia ib=>simp only [jEval,bEval,ia,ib,chain_add]
 | mul a b ia ib=>simp only [jEval,bEval,ia,ib,chain_mul]

/-- At a pair of distinct spinor slots let h_xy denote a mixed second
partial of an arbitrary polynomial. This identity derives the invariant
contraction from the physical Cartan, raising and lowering generators:
4 (Ji·Jj) = E_i E_j − 2[ij](∂ix∂jy−∂iy∂jx). -/
theorem schwinger_dot (x y s t hxx hxy hyx hyy:R) :
    (x*s*hxx-x*t*hxy-y*s*hyx+y*t*hyy)+2*(x*t*hyx+y*s*hxy)=
      (x*s*hxx+x*t*hxy+y*s*hyx+y*t*hyy)-2*(x*t-y*s)*(hxy-hyx) := by grind
#print axioms jet_chain
#print axioms schwinger_dot
end LQG.Geometry.FourSpinorJets
