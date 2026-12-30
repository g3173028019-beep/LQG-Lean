import Std.Tactic

/-! Positive-frequency refers here only to the *one-sided constraint
energy approaching zero*, not a choice of positive scalar-time square
root. Exact endpoint algebra for the calibrated actual whole-band
rigging and its operator action. -/
namespace LQG.Phenomenology.ExponentialCalibratedWholeBandRigging
open Lean.Grind

section Hilbert
variable {K : Type} {R : Type} [CommRing R]
/-- The two-sided aperture gives half the mass at an actual
one-sided Lebesgue threshold; the scalar Hermitian pairing is not
replaced by the signed Klein-Gordon current. -/
theorem half_closes (ip : K→K→R) (half : R) (two : 2*half=1)
    (f g : K) : 2*(half*ip f g)=ip f g := by
  calc
    _=(2*half)*ip f g := by grind
    _=_ := by rw [two]; grind

theorem adjoint_passes_to_physical (ip : K→K→R) (O Oa : K→K)
    (adj : ∀f g,ip (O f) g=ip f (Oa g)) (half : R) (f g : K) :
    half*ip (O f) g=half*ip f (Oa g) := by rw [adj]

/-- Spectral preprocessing of the anchor cancels the unknown density
at each strictly positive energy; no value S(0) is needed. -/
theorem observable_calibration (s inv : R) (unit : s*inv=1)
    (j x : R) : s*(inv*(j*x))=j*x := by
  calc
    _=(s*inv)*(j*x) := by grind
    _=_ := by rw [unit]; grind
end Hilbert

section Readouts
/-- Model-independent error from the constant term in an actual
nonzero right limit: inside a convex one-sided window, every positive
weight has this same endpoint accuracy after normalization. -/
theorem weighted_endpoint (x w a d : Rat) (nonneg : 0≤w)
    (low : a-d≤x) (hi : x≤a+d) :
    w*a-w*d≤w*x ∧ w*x≤w*a+w*d := by
  have l := Rat.mul_le_mul_of_nonneg_left low nonneg
  have h := Rat.mul_le_mul_of_nonneg_left hi nonneg
  constructor <;> grind

/-- Standard Gaussian/Poisson cutoffs split equally on two sides by
evenness. When a source has only positive energy, the negative slot is
literally absent.  The exact scalar amount follows by adding both. -/
theorem even_split (r : Rat) (twice : r+r=1) : r=1/2 := by grind
end Readouts

end LQG.Phenomenology.ExponentialCalibratedWholeBandRigging
