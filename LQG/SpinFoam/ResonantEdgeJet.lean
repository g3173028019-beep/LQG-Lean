import Lean
namespace LQG.SpinFoam.ResonantEdgeJet
open Lean.Grind
variable {K : Type} [CommRing K]
theorem logHeightCurvature (c s u : K) (h : c^2-s^2=1) :
 (c+u*s)^2-(s+u*c)^2=1-u^2 := by
 have hu : u^2*(c^2-s^2)=u^2 := by rw [h]; grind only
 grind only
theorem pairedGroupOffsets (left right h k q : Int) (hl : left=h) (hr : right=h+q) :
 (left-(h-k))+(right-(h-k))=2*k+q := by omega
theorem wallShift (ja jb na nb : Int) :
 ((ja+na)-(jb+nb))-(ja-jb)=na-nb := by omega
theorem signError (d u : Nat) (h : u≤d) : d*(d-u)≤(d+u)*(d-u) :=
 Nat.mul_le_mul_right _ (by omega)
#print axioms logHeightCurvature
end LQG.SpinFoam.ResonantEdgeJet
