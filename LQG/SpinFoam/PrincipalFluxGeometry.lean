import Lean
import Std

/-! Cleared integer form of the true half-integer compact pair-cross
spectrum. Actual pair spins j=a/2,k=b/2, pair dot x=z/8; multiplying
the physical squared cross by 64 gives cross64 a b z. -/
namespace LQG.SpinFoam.PrincipalFluxGeometry
open Lean.Grind Std

def cross64 (a b z : Int) : Int :=
  4*a*(a+2)*b*(b+2)-z*z-8*z

theorem aligned64 (a b : Int) :
    cross64 a b (2*a*b) = 8*a*b*(a+b) := by
  unfold cross64
  grind

theorem antialigned64 (a b : Int) :
    cross64 a b (-2*b*(a+2)) = 8*(a+2)*b*(a-b+2) := by
  unfold cross64
  grind

/-- Exact universal integer endpoints and full interval bound.
Physical a,b are doubled spins, z is eight times the pair dot
from the exact pair Casimir. No finite sampling is used. -/
theorem pair_cross_floor64 (a b z : Int) (hb : 1 ≤ b) (hba : b ≤ a)
    (hlo : -2*b*(a+2) ≤ z) (hhi : z ≤ 2*a*b) :
    8*a*a ≤ cross64 a b z := by
  have ha : 0 ≤ a := by omega
  have hb0 : 0 ≤ b := by omega
  have hm : 0 ≤ b-1 := by omega
  have hh1 : 0 ≤ a*(a*(b-1)) := Int.mul_nonneg ha (Int.mul_nonneg ha hm)
  have hh2 : 0 ≤ a*b*b := Int.mul_nonneg (Int.mul_nonneg ha hb0) hb0
  have hhigh : 8*a*a ≤ cross64 a b (2*a*b) := by
    rw [aligned64]
    grind
  have hh3 : 0 ≤ (b-1)*(a-b) := Int.mul_nonneg hm (by omega)
  have hh4 : a ≤ b*(a-b+2) := by grind
  have hh5 : 0 ≤ (a+2)*(b*(a-b+2)-a) :=
    Int.mul_nonneg (by omega) (by omega)
  have hlow : 8*a*a ≤ cross64 a b (-2*b*(a+2)) := by
    rw [antialigned64]
    grind
  by_cases hs : z+(-2*b*(a+2))+8 ≤ 0
  · have hp : 0 ≤ (z-(-2*b*(a+2)))*(-(z+(-2*b*(a+2))+8)) :=
      Int.mul_nonneg (by omega) (by omega)
    have he : cross64 a b (-2*b*(a+2)) ≤ cross64 a b z := by
      unfold cross64
      grind
    omega
  · have hz : 0 ≤ z+2*a*b+8 := by omega
    have hp : 0 ≤ (2*a*b-z)*(z+2*a*b+8) :=
      Int.mul_nonneg (by omega) hz
    have he : cross64 a b (2*a*b) ≤ cross64 a b z := by
      unfold cross64
      grind
    omega

/-- Largest physical slice d obeys doubled h≤3d; the same
cleared squared scale is inherited by the actual cross lower. -/
theorem largest_slice_scale (h a : Int) (hh : 0 ≤ h) (ha : 0 ≤ a)
    (hg : h ≤ 3*a) : h*h ≤ 9*a*a := by
  have hp : 0 ≤ (3*a-h)*(3*a+h) := Int.mul_nonneg (by omega) (by omega)
  grind

#print axioms pair_cross_floor64
#print axioms largest_slice_scale
end LQG.SpinFoam.PrincipalFluxGeometry
