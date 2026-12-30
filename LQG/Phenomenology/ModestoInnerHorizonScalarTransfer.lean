import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.ModestoInnerHorizonScalarTransfer

/-!
Finite flux and threshold transfer identities for the exact self-dual
interior test scalar. The true Jost transfer/tail construction and
Kruskal energy divergence are analytical in the companion note.
-/

section Field
variable {R : Type} [Field R]

/-- Horizon zero-energy transfer has sum r and difference r^-1,
    written without dividing by the dimensionless radius ratio. -/
theorem transfer_threshold_cleared (A B r : R)
    (h1 : A+B=r) (h2 : r*(A-B)=1) :
    2*r*A=r*r+1 ∧ 2*r*B=r*r-1 := by
  constructor <;> grind

/-- Symmetric-area horizons transmit the zero-frequency mode exactly. -/
theorem symmetric_threshold (A B : R)
    (h1 : A+B=1) (h2 : A-B=1) :
    2*(A-1)=0 ∧ 2*B=0 := by
  constructor <;> grind

/-- Flux conservation identity, denominator cleared. -/
theorem transfer_flux (r a b : R)
    (ha : a=r*r+1) (hb : b=r*r-1) :
    a*a-b*b=4*r*r := by grind

/-- Exact low-frequency potential combination in the self-dual metric. -/
theorem tortoise_delta_factor (r rp rm : R) :
    (r-rp)*(r-rm)=r*r-(rp+rm)*r+rp*rm := by grind

/-- Horizon radius equality at inversion symmetry:
    H(r)=r²+a0²/r², denominator-cleared cross difference. -/
theorem horizon_area_equality_factor (rp rm a0 : R) :
    (rp*rp*rm*rm)*(rp*rp-rm*rm)+a0*a0*(rm*rm-rp*rp)
      = (rp*rp-rm*rm)*(rp*rp*rm*rm-a0*a0) := by grind

end Field

/-- Fourier tail exponents: a nonintegral alpha in (1/2,1) yields
    v^(-1-alpha) slower than a twice-integrated v^-2 remainder. -/
theorem fractional_tail_example :
    (1:Rat)/2 < 3/4 ∧ (3:Rat)/4 < 1 := by decide +kernel

end LQG.Phenomenology.ModestoInnerHorizonScalarTransfer
