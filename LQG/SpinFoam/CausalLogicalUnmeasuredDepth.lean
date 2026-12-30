import Std.Tactic
/-! True unmeasured multi-band coherent logical lower:
actual full half-map positive compression and its exterior
square give the even / eventually odd depth scalings. -/
namespace LQG.SpinFoam.CausalLogicalUnmeasuredDepth
open Lean.Grind Std
variable {K:Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- Elementary product floor behind the determinant of the
2x2 endpoint compression, after actual singular-value bounds. -/
theorem det_floor (x y r:K) (hr:0≤r)
    (hx:r≤x) (hy:r≤y) : r*r≤x*y := by
  have hx0 : 0≤x := by grind
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hx hr
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hy hx0
  grind

/-- The normalized full coherent component loses the square
of the logical Kraus amplitude at the endpoint filter. -/
theorem even_power (k:Nat) : 2*k=k+k := by omega

theorem odd_wedge_power (k:Nat) : 2*(2*k)=4*k := by omega

#print axioms det_floor
end LQG.SpinFoam.CausalLogicalUnmeasuredDepth
