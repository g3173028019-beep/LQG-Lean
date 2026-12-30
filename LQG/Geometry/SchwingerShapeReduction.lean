import LQG.Geometry.FourSpinorJets
/-! Arbitrary equal face spin. Invariant holomorphic coordinates
u=[01][23], v=[02][13]. Perform the mixed spinor derivatives *before*
invariant reduction, and recover explicit radial operators on every
polynomial in u,v. No asymptotics or recoupling-coefficient tables. -/
namespace LQG.Geometry.SchwingerShapeReduction
open Lean.Grind LQG.Geometry.FourSpinorJets
set_option maxHeartbeats 2000000
inductive Leg | a | b | c | d deriving DecidableEq
inductive Pair | ab | ac | bc deriving DecidableEq
def left : Pair→Leg | .ab|.ac=>.a | .bc=>.b
def right : Pair→Leg | .ab=>.b | .ac|.bc=>.c
variable {R:Type} [CommRing R]
abbrev Boundary (R:Type) := Leg→Bool→R
def bracket (z:Boundary R) (i j:Leg) := z i false*z j true-z i true*z j false
def U (z:Boundary R) := bracket z .a .b*bracket z .c .d
def V (z:Boundary R) := bracket z .a .c*bracket z .b .d

theorem pluecker (z:Boundary R) : bracket z .a .d*bracket z .b .c=V z-U z := by
 unfold V U bracket;grind
def tangent (z:Boundary R) (p:Pair) (lr:Bool) (k:Leg) (b:Bool) : J R :=
 ⟨z k b,if k=left p ∧ b=lr then 1 else 0,if k=right p ∧ b=(!lr) then 1 else 0,0⟩
def detJ (s:Leg→Bool→J R) (i j:Leg) := js (jm (s i false) (s j true)) (jm (s i true) (s j false))
def ju (z:Boundary R) (p:Pair) (b:Bool) := let s:=tangent z p b; jm (detJ s .a .b) (detJ s .c .d)
def jv (z:Boundary R) (p:Pair) (b:Bool) := let s:=tangent z p b; jm (detJ s .a .c) (detJ s .b .d)
theorem basepoint (z:Boundary R) (p:Pair) (b:Bool) : (ju z p b).f=U z ∧ (jv z p b).f=V z := by
 simp [ju,jv,detJ,jm,js,U,V,bracket,tangent]

/-- Five contractions: coefficient of F_u,F_v,F_uu,F_uv,F_vv. -/
def contraction (w:R) (a b c d:J R) : R×R×R×R×R :=
 ⟨w*(a.h-c.h),w*(b.h-d.h),w*(a.l*a.r-c.l*c.r),
  w*(a.l*b.r+b.l*a.r-c.l*d.r-d.l*c.r),w*(b.l*b.r-d.l*d.r)⟩
def actual (z:Boundary R) (p:Pair) := contraction (bracket z (left p) (right p))
    (ju z p false) (jv z p false) (ju z p true) (jv z p true)
def radial : Pair→R→R→R×R×R×R×R
 | .ab,u,v=>(2*u,u,u^2,2*u*v,u*v)
 | .ac,u,v=>(v,2*v,u*v,2*u*v,v^2)
 | .bc,u,v=>(u-v,v-u,u^2-u*v,0,v^2-u*v)

theorem coefficients (z:Boundary R) (p:Pair) : actual z p=radial p (U z) (V z) := by
 cases p <;>
  simp [actual,contraction,ju,jv,detJ,jm,js,U,V,bracket,tangent,left,right,radial,Prod.mk.injEq] <;>
  repeat (first | apply And.intro | grind)

def contractB (s:R×R×R×R×R) (f:B R) :=
 s.1*f.u+s.2.1*f.v+s.2.2.1*f.uu+s.2.2.2.1*f.uv+s.2.2.2.2*f.vv
def pairAct (z:Boundary R) (p:Pair) (f:Poly R) :=
 bracket z (left p) (right p)*((jEval f (ju z p false) (jv z p false)).h-
   (jEval f (ju z p true) (jv z p true)).h)
theorem radial_action (z:Boundary R) (p:Pair) (f:Poly R) :
    pairAct z p f=contractB (radial p (U z) (V z)) (bEval f (U z) (V z)) := by
 rw [←coefficients];unfold pairAct
 simp only [jet_chain,(basepoint z p _).1,(basepoint z p _).2,actual,contraction,contractB,chain];grind
#print axioms coefficients
#print axioms radial_action
end LQG.Geometry.SchwingerShapeReduction
