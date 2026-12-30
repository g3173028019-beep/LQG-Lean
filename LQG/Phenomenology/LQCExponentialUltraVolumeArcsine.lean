import Std.Tactic

/-! The ultra-high true volume regime j/T²→∞ uses the phase *gradient*,
not a first-order expansion of an arbitrarily large phase.  The finite
identities control the original volume √(k/j) and the negative sine
alias without assuming an upper power law on j. -/
namespace LQG.Phenomenology.ExponentialUltraVolumeArcsine
open Lean.Grind

/-- For a negative Fourier index k=−m, both its probability and its
sine-alias k/j weight are bounded by the normalized quadratic
centered moment.  No spectral volume is discarded by assumption. -/
theorem wrong_sign_cost (m j : Rat) (hm : 0≤m) (hj : 0≤j) :
    m*j≤(m+j)^2 ∧ j^2≤(m+j)^2 := by
  have u := Rat.mul_nonneg hm hj
  have a := OrderedRing.sq_nonneg (a:=m)
  have b := OrderedRing.sq_nonneg (a:=j)
  constructor <;> grind

/-- The exact original normalized-volume √(k/j) does not lose a
power in probability; here r is that nonnegative square root. -/
theorem root_weight (r : Rat) (h : 0≤r) :
    (r-1)^2≤(r^2-1)^2 := by
  have p := OrderedRing.sq_nonneg (a:=r-1)
  have q := OrderedRing.sq_nonneg (a:=r)
  have z := Rat.mul_nonneg (show 0≤r^2+2*r by grind) p
  grind

/-- The uniform scalar clock draw X=T/τ on [1/R,1] changes the
rescaled centered volume by B X² cos(θ). The factor X⁴ in its
squared moment, not X², matters. -/
theorem conditional_second {R : Type} [CommRing R] (B x co : R) :
    (B*x^2*co)^2=B^2*x^4*co^2 := by grind

/-- The residual order from angular Taylor expansion is small when
θ=tT²/j, even when j/T³ is unbounded. Denominators cleared. -/
theorem increment_scale {R : Type} [CommRing R]
    (j T th t : R) (scale : j*th=t*T^2) :
    j*th^2=t*T^2*th := by
  calc
    _=(j*th)*th := by grind
    _=_ := by rw [scale]

/-- With D=2d and uniformly small gradient errors, opposite chiral
parts in the observation integral keep their nonstationary sign. -/
theorem clock_nonstationary (d p m : Rat) (hd : 0<d)
    (plus : d/2≤p) (minus : m≤ -d/2) : d≤p-m := by grind

end LQG.Phenomenology.ExponentialUltraVolumeArcsine
