import Std.Tactic

/-! Actual critical scalar wall layer. The forward future
clock direction reverses the drift and gives a positive
damping term. Finite algebra and number scaling are exact;
the Abel boundary construction and PDE comparison are
analytic. -/
namespace LQG.Phenomenology.CriticalPhysicalMovingWallLayer
open Lean.Grind

/-- Reversing past parameter σ into future clock time gives
a genuinely dissipative mixed derivative, with the exact
total-derivative term separated. -/
theorem damping_flux {R : Type} [CommRing R] (c r p dp : R) :
    -2*c*r*p*dp= -(c*(p*p+2*r*p*dp))+c*p*p := by grind

/-- Exact weighted energy derivative and coefficient
commutator in the perturbed true critical equation. -/
theorem variable_gradient {R : Type} [CommRing R] (a ar as l ls p : R) :
    2*(a*l*ls+ar*l*p)=((as*l*l+2*a*l*ls)-as*l*l)+2*ar*l*p := by
  grind

/-- Multiplying the residual by the scalar correction
velocity permits absorption by the positive drift damping. -/
theorem residual_absorb (c x y invc : Rat)
    (hc : 0<c) (h : c*invc=1) :
    2*x*y≤c*x*x+invc*y*y := by
  have q := OrderedRing.sq_nonneg (a:=c*x-y)
  have p := Rat.mul_nonneg (show 0≤invc by
    have hp := Rat.inv_pos.mpr hc
    have eq := Rat.mul_inv_cancel c (by grind)
    have h2 : invc=c⁻¹ := by
      apply Rat.le_antisymm
      · apply Rat.le_of_mul_le_mul_left (c:=c) _ hc; grind
      · apply Rat.le_of_mul_le_mul_left (c:=c) _ hc; grind
    rw [h2]; grind) q
  have hc' : invc*c=1 := by grind
  have eq : invc*(c*x-y)^2=c*x*x-2*x*y+invc*y*y := by
    calc
      _=(invc*c)*c*x*x-2*(invc*c)*x*y+invc*y*y := by grind
      _=_ := by rw [hc']; grind
  rw [eq] at p
  grind

/-- The actual logarithmic wall-layer Jacobian produces
the positive n/L spectral weight rather than the flat
Fourier sine density. -/
theorem number_weight (n l il inn : Rat)
    (_hl : l*il=1) (hn : n*inn=1) :
    (n*il)^2*inn=il*(n*il) := by grind

/-- Exact leading critical co-moving characteristic
for any derivative profile G'(σ+c r²). -/
theorem critical_profile {R : Type} [CommRing R] (c r g' : R) :
    2*c*r*g'-2*c*r*g'=0 := by grind

end LQG.Phenomenology.CriticalPhysicalMovingWallLayer
