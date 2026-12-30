import LQG.Canonical.CubicDustGeneralFlatKernel

/-! Exact angular and material homothety arithmetic behind the
original all-coframe scalar nested lapse test. Analytic attachment:
canonical-dust-lapse-regularity-interface.md. No continuum theorem
is asserted in Lean by these finite coefficient identities. -/
namespace LQG.Canonical.CubicDustLapseRegularityInterface

/-- Use q=sin(κ/2), p=cos²(κ/2), r²=2 sin²κ=8q²p.
The original eighth-order anomaly factor is exact. -/
theorem angularEighth (q p r2 : Rat)
    (hp : p-1 = -q^2) (hr : r2=8*q^2*p) :
    (r2*(p+1)/2)^2*p*(p-1)^2*(p+2)
      = 16*q^8*p^3*(p+1)^2*(p+2) := by grind

/-- At small κ, q/κ→1/2 and p→1; the resulting leading coefficient
is 3/4 in the physical eighth-power expansion. -/
theorem leadingFactor :
    (16:Rat)*(1/2)^8*1^3*(1+1)^2*(1+2) = 3/4 := by grind

/-- Actual E_μ=μ E, G_μ=μ²G gives a μ^8 Gram minor. -/
theorem gramScaling (μ b c f : Rat) :
    (μ^2*b)*(μ^2*c)*((μ^2*b)*(μ^2*c)-(μ^2*f)^2)
      = μ^8*b*c*(b*c-f^2) := by grind

/-- det E scales μ³, V⁴ scales μ¹²; multiplying the genuine
Gram minor restores exactly μ^-1 per vertex. Cleared at μ>0,
so no division by a collapsed cell was ever used. -/
theorem materialCellScaling (μ det v minor cell : Rat)
    (hm : 0<μ)
    (h : cell*(μ^3*v)^4 = (μ^3*det)*(μ^8*minor)) :
    μ*cell*v^4 = det*minor := by
  have hn : μ ≠ 0 := by grind
  have hk : (μ*cell*v^4-det*minor)*μ^11=0 := by grind
  have hpow : μ^11 ≠ 0 := by
    intro hzero
    have h1 : μ^10*μ=0 := by grind
    have h2 := Rat.mul_eq_zero.mp h1
    have h10 : μ^10=0 := h2.resolve_right hn
    have h3 : μ^5*μ^5=0 := by grind
    have h4 := Rat.mul_eq_zero.mp h3
    have h5 : μ^5=0 := by grind
    have h6 : μ^4*μ=0 := by grind
    have h7 := Rat.mul_eq_zero.mp h6
    have h8 : μ^4=0 := h7.resolve_right hn
    have h9 : μ^2*μ^2=0 := by grind
    have h10' := Rat.mul_eq_zero.mp h9
    have h11 : μ^2=0 := by grind
    have h12 : μ*μ=0 := by grind
    have h13 := Rat.mul_eq_zero.mp h12
    grind
  have hz := (Rat.mul_eq_zero.mp hk).resolve_right hpow
  grind

/-- Critical well-resolved mode exponents: with amplitude m^-d the
exact anomaly envelope is μ^(4−(8−2d)a). -/
theorem amplitudeCritical :
    (4:Rat)-(8-2*0)*(1/2)=0 ∧
    (4:Rat)-(8-2*1)*(2/3)=0 ∧
    (4:Rat)-(8-2*2)*1=0 := by grind

/-- The complete Euler-gradient product discrepancy pays both
differences. This is the exact scalar identity used in the uniform
finite-stencil bracket comparison before Riemann summation. -/
theorem eulerProductDifference (a b a0 b0 : Rat) :
    a*b-a0*b0 = (a-a0)*b+a0*(b-b0) := by grind

#print axioms angularEighth
#print axioms leadingFactor
#print axioms gramScaling
#print axioms materialCellScaling
#print axioms amplitudeCritical
#print axioms eulerProductDifference

end LQG.Canonical.CubicDustLapseRegularityInterface
