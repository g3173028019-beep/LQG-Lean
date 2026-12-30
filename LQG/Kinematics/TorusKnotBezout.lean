import LQG.Kinematics.TrefoilPhaseEquation
/-! The integer windings in any primitive torus-knot graph, including
mixed signs, admit a single global phase, not a branch choice. The
Bézout identity is a checkable arithmetic certificate; no classification
of continuous ambient knots or equality of their Wilson states is used. -/
namespace LQG.Kinematics.Trefoil.TorusKnot
universe u
open Lean.Grind ClosedCarrier ClosedCarrier.Laws
variable {R:Type u} [CommRing R]
theorem power_product (p q:Phase R) (n:Int):
    deckPower (p*q) n=deckPower p n*deckPower q n:=by
  refine steps_determine (p*q) (f:=deckPower (p*q)) (h:=fun n=>deckPower p n*deckPower q n)
    ?_ (power_step _) ?_ n
  · simp only [power_zero,unitL]
  · intro k;change deckPower p (k+1)*deckPower q (k+1)=(deckPower p k*deckPower q k)*(p*q)
    rw [power_step,power_step];simp only [assoc]
    rw [←assoc p (deckPower q k) q,comm p (deckPower q k),assoc]
theorem repeated (p:Phase R) (m n:Int):deckPower (deckPower p m) n=deckPower p (m*n):=by
  refine steps_determine (deckPower p m) (f:=deckPower (deckPower p m)) (h:=fun k=>deckPower p (m*k)) ?_ (power_step _) ?_ n
  · rw [Int.mul_zero,power_zero,power_zero]
  · intro k;rw [Int.mul_add,Int.mul_one,power_add]
structure Slope where
  first:Int
  second:Int
  a:Int
  b:Int
  primitive:first*a+second*b=1

def winding (s:Slope) (p:Phase R):Phase R×Phase R:=(deckPower p s.first,deckPower p s.second)
def reconstructPhase (s:Slope) (v:Phase R×Phase R):Phase R:=deckPower v.1 s.a*deckPower v.2 s.b
def slopeEq (s:Slope) (v:Phase R×Phase R):Prop:=deckPower v.1 s.second=deckPower v.2 s.first
theorem in_equation (s:Slope) (p:Phase R):slopeEq s (winding s p):=by
  unfold slopeEq winding;dsimp only
  rw [repeated,repeated,Int.mul_comm]
theorem no_extra_cover (s:Slope) (p:Phase R):reconstructPhase s (winding s p)=p:=by
  change deckPower (deckPower p s.first) s.a*deckPower (deckPower p s.second) s.b=p
  rw [repeated,repeated,←power_add,s.primitive,power_one]
theorem no_extra_component (s:Slope) (v:Phase R×Phase R) (h:slopeEq s v):
    winding s (reconstructPhase s v)=v:=by
  have e:deckPower v.1 s.second=deckPower v.2 s.first:=h
  have h₁:deckPower v.2 (s.b*s.first)=deckPower v.1 (s.second*s.b):=by
    rw [Int.mul_comm s.b s.first,←repeated v.2 s.first s.b,←e,repeated]
  have h₂:deckPower v.1 (s.a*s.second)=deckPower v.2 (s.first*s.a):=by
    rw [Int.mul_comm s.a s.second,←repeated v.1 s.second s.a,e,repeated]
  apply Prod.ext
  · change deckPower (deckPower v.1 s.a*deckPower v.2 s.b) s.first=v.1
    simp only [power_product,repeated];rw [h₁,Int.mul_comm s.a s.first,←power_add,s.primitive,power_one]
  · change deckPower (deckPower v.1 s.a*deckPower v.2 s.b) s.second=v.2
    simp only [power_product,repeated];rw [h₂,Int.mul_comm s.b s.second,←power_add,s.primitive,power_one]
theorem exact_phase (s:Slope) (v:Phase R×Phase R):slopeEq s v ↔ ∃p:Phase R,winding s p=v:=by
  constructor
  · exact fun h=>⟨_,no_extra_component s v h⟩
  · rintro ⟨p,rfl⟩;exact in_equation s p
theorem phase_injective (s:Slope) {p q:Phase R} (h:winding s p=winding s q):p=q:=by
  rw [←no_extra_cover s p,←no_extra_cover s q,h]
#print axioms no_extra_component
#print axioms phase_injective
end LQG.Kinematics.Trefoil.TorusKnot
