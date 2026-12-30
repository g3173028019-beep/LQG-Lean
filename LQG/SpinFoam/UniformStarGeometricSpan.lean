import Std.Tactic

/-! Exact monotonic comparison for two different matched face areas in
the actual two-modulus cap. The projective-coordinate spectral rank
argument is analytical; this module records its nonzero-Jacobian
ordered-field nucleus. -/
namespace LQG.SpinFoam.UniformStarGeometricSpan
open Lean.Grind Std
set_option linter.unusedSectionVars false
variable {K:Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- k=a/b, u=R²/b, x=(V/R)². The acute zero-offset branch
satisfies k²=x+u² x (1-x). -/
def area (u x:K):K:=x+u^2*x*(1-x)
def den (u x:K):K:=1+u^2*(1-2*x)
def num (u x k:K):K:=u^2*x+k

theorem area_difference (u x y:K):
    area u y-area u x=(y-x)*(1+u^2*(1-x-y)) := by
  unfold area; grind only

theorem acute_order (u x y k j:K) (hu:0<u)
    (hx:2*x<1) (hy:2*y<1) (hk:0<k) (hj:k<j)
    (a:area u x=k^2) (b:area u y=j^2) : x<y := by
  have uu:=OrderedRing.mul_pos hu hu
  have q:=OrderedRing.mul_pos uu (show 0<1-x-y by grind)
  have p:0<1+u^2*(1-x-y):=by grind only
  have v:=OrderedRing.mul_pos (show 0<j-k by grind) (show 0<j+k by grind)
  have hh:=area_difference u x y
  rw [a,b] at hh
  by_cases h:x<y
  · exact h
  · have z:=OrderedRing.mul_nonneg (show 0≤x-y by grind) (Preorder.le_of_lt p)
    grind only

/-- The scaled derivative is -2R/l times this ratio. Strict ordering
of two matched areas yields a genuinely nonzero complex Jacobian. -/
theorem strict_ratio_cross (u x y k j:K) (hu:0<u)
    (hx:0≤x) (hy:2*y<1) (hxy:x<y) (hk:0<k) (hj:k<j) :
    num u x k * den u y < num u y j * den u x := by
  have uu:=OrderedRing.mul_pos hu hu
  have a:=OrderedRing.mul_nonneg (Preorder.le_of_lt uu) hx
  have b:=OrderedRing.mul_pos uu (show 0<y-x by grind)
  have c:=OrderedRing.mul_pos uu (show 0<1-2*y by grind)
  have n0:0<num u x k:=by unfold num; grind only
  have d0:0<den u y:=by unfold den; grind only
  have nn:num u x k<num u y j:=by unfold num; grind only
  have dd:den u y≤den u x:=by unfold den; grind only
  have ny:0≤num u y j:=by grind
  have p:=OrderedRing.mul_lt_mul_of_pos_right nn d0
  have q:=OrderedRing.mul_le_mul_of_nonneg_left dd ny
  exact Preorder.lt_of_lt_of_le p q

/-- The finite coefficient degree after replacing algebraic generators
is linear in the total spin. This two-exponent count is the elementary
rank upper ledger, not a kernel proof of coherent analytic continuation. -/
theorem monomial_budget (d i j:Nat) (h:i+j≤d):i≤d ∧ j≤d := by omega

#print axioms area_difference
#print axioms acute_order
#print axioms strict_ratio_cross
end LQG.SpinFoam.UniformStarGeometricSpan
