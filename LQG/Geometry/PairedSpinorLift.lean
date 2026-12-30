import LQG.Geometry.EqualSpinShapeTransfer
/-! Enlarge two opposite face representations, without changing the
other two. Multiplying by B^p, B=[01], raises faces 0 and 1 from j to
j+p/2. Actual crossed spinor derivatives are taken before factoring B^p:
in particular none of the results relies on dividing by a bracket. -/
namespace LQG.Geometry.PairedSpinorLift
open Lean.Grind LQG.Geometry.SchwingerShapeReduction LQG.Geometry.EqualSpinShapeTransfer
open LQG.Geometry.FourSpinorJets
set_option maxHeartbeats 2600000
variable {R:Type} [CommRing R]
attribute [local instance] Semiring.natCast

def B0 (z:Boundary R) := bracket z .a .b
def bj (z:Boundary R) (p:Pair) (s:Bool) := detJ (tangent z p s) .a .b
theorem bj0 (z:Boundary R) (p:Pair) (s:Bool) : (bj z p s).f=B0 z := by
 simp [bj,B0,bracket,detJ,tangent,js,jm]
def powerJet (q:Nat) (g:J R) := jEval (powP .u q) g (jc 0)
theorem jet_rule (q:Nat) (g:J R) :
 powerJet q g=⟨g.f^q,first q g.f*g.l,first q g.f*g.r,
 first q g.f*g.h+second q g.f*g.l*g.r⟩ := by
 unfold powerJet;rw [jet_chain,du];simp only [chain,jc,J.mk.injEq];grind

-- Four mixed-contraction coefficients involving at least one B derivative.
def four (w:R) (b u v c x y:J R) :=
 (w*(b.h-c.h),w*(b.l*b.r-c.l*c.r),
 w*(b.l*u.r+b.r*u.l-c.l*x.r-c.r*x.l),
 w*(b.l*v.r+b.r*v.l-c.l*y.r-c.r*y.l))
def coeff (z:Boundary R) (p:Pair) := four (bracket z (left p) (right p))
 (bj z p false) (ju z p false) (jv z p false) (bj z p true) (ju z p true) (jv z p true)
theorem physical_coeff (z:Boundary R) :
 coeff z .ab=(2*B0 z,(B0 z)^2,2*B0 z*U z,2*B0 z*V z) ∧
 coeff z .ac=(0,0,B0 z*V z,B0 z*V z) := by
 constructor <;>
   simp [coeff,four,bj,B0,ju,jv,tangent,bracket,jm,js,detJ,left,right,U,V,Prod.mk.injEq] <;>
   repeat (first | apply And.intro | grind)

def lifted (z:Boundary R) (p:Pair) (q:Nat) (f:Poly R) :=
 let side:=fun s=>(jm (powerJet q (bj z p s)) (jEval f (ju z p s) (jv z p s))).h
 bracket z (left p) (right p)*(side false-side true)
def correction (b:R) (q:Nat) (F:B R) (c:R×R×R×R) :=
 first q b*(c.1*F.f+c.2.2.1*F.u+c.2.2.2*F.v)+second q b*c.2.1*F.f
theorem product_rule (z:Boundary R) (p:Pair) (q:Nat) (f:Poly R) :
 lifted z p q f=(B0 z)^q*pairAct z p f+correction (B0 z) q (bEval f (U z) (V z)) (coeff z p) := by
 unfold lifted pairAct correction coeff
 simp only [jet_rule,bj0,jet_chain,(basepoint z p _).1,(basepoint z p _).2,jm,chain,four];grind

/-- The Euler derivatives of F are physical derivatives in the genuine
invariant coordinates. The second row mixes U into V even for q=1. -/
theorem radial_lift (z:Boundary R) (q:Nat) (f:Poly R) :
 let h:=B0 z;let u:=U z;let v:=V z;let s:=bEval f u v
 lifted z .ab q f=h^q*(pairAct z .ab f+(q:R)*((q:R)+1)*s.f+
     2*(q:R)*(u*s.u+v*s.v)) ∧
 lifted z .ac q f=h^q*(pairAct z .ac f+(q:R)*v*(s.u+s.v)) := by
 let h:=B0 z;let u:=U z;let v:=V z;let s:=bEval f u v
 have e:=euler1 q h;have ee:=eulerSq q h
 have ⟨a,b⟩:=physical_coeff z
 simp only [product_rule,a,b,correction]
 change _=h^q*(pairAct z .ab f+(q:R)*((q:R)+1)*s.f+2*(q:R)*(u*s.u+v*s.v)) ∧
   _=h^q*(pairAct z .ac f+(q:R)*v*(s.u+s.v))
 constructor
 · calc _ = h^q*pairAct z .ab f+2*(h*first q h)*(s.f+u*s.u+v*s.v)+(h^2*second q h)*s.f := by dsimp [s,u,v,h];grind
        _ = _ := by rw [e,ee];grind
 · calc _ = h^q*pairAct z .ac f+(h*first q h)*v*(s.u+s.v) := by dsimp [s,u,v,h];grind
        _ = _ := by rw [e];grind
#print axioms radial_lift
end LQG.Geometry.PairedSpinorLift
