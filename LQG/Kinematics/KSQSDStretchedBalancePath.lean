import LQG.Kinematics.KSQSDStretchedDepthBarrier

/-! Mixed wedge moves one small ray upward and the large
stretched ray downward by one fundamental half unit.
Its exact nonzero polynomial coefficient and the sharp
equal-spin endpoint depth budget. -/
namespace LQG.Kinematics.KS.QSDStretchedBalancePath
open Lean.Grind

section
variable {F : Type} [CommRing F]

/-- The exact mixed-wedge reduced highest-weight numerator
from the symbolic rational actual row action. -/
theorem mixed_coefficient (n : F) :
    4608*n^6+11136*n^5+9536*n^4+3456*n^3+448*n^2
      =64*n^2*(n+1)*(2*n+1)*(3*n+1)*(12*n+7) := by grind

def c (n:F) := 64*n^2*(n+1)*(2*n+1)*(3*n+1)*(12*n+7)

/-- Two nonzero old one-defect rows with two fourth-end
weights 1 and 1/(3n); denominators cleared by 3 n². -/
theorem mixed_weight (n:F) :
    (6*n+2)*c n^2
      =8192*n^4*(n+1)^2*(2*n+1)^2*(3*n+1)^3*(12*n+7)^2 := by
  unfold c
  grind

theorem mixed_target_pole (n:F) :
    n^2*(n+1)*(3*n+1)=3*n^4+4*n^3+n^2 := by grind
end

/-- Doubled spin units: total endpoint capacity enforces
both the aggregate shift and the large-ray shift. Their
minimum possible maximum is 3j (six units per j/2). -/
theorem optimal_depth (j s m : Int)
    (hb:6*j-2*s≤m)
    (hagg:2*s≤m) :
    3*j≤m := by omega

theorem outside_low (j s m : Int) (hj:0≤j) (hs:s≤j)
    (h:6*j-2*s≤m) : 3*j≤m := by omega

theorem outside_high (j s m : Int) (hj:0≤j) (hs:3*j≤s)
    (h:4*s-6*j≤m) : 3*j≤m := by omega

theorem achievable_shifts (k : Nat) :
    2*k+k=3*k ∧ 6*k-3*k=3*k ∧ 2*(2*k+2*k+2*k)=12*k := by omega

end LQG.Kinematics.KS.QSDStretchedBalancePath

