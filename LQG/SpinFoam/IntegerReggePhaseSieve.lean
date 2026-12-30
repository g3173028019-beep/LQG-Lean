import Std.Tactic
/-! Coarse finite counting nucleus for the genuine local Regge
orientation-phase sieve on the exact radial spin grid. The
companion supplies the actual Lorentzian phase derivatives,
the standard unfiltered stationary-phase input and its scope. -/
namespace LQG.SpinFoam.IntegerReggePhaseSieve

/-- If each of the 24 actual cells excludes at most one of M
consecutive integer middle-area values, a positive proportion
remains. The analytic phase nonresonance proves the premise. -/
theorem block_keeps_half (M bad:Int) (hM:48≤M) (hb:bad≤24):
    M≤2*(M-bad) := by omega

theorem concrete_block : (100:Int)-24=76 ∧ 50≤76 := by decide

/-- The total local product scale in the established standard
raw coherent Lorentz vertex normalization; it is NOT a lower
on the subsequent full side-tag or spin sums. -/
theorem cell_product_exponent : (24*12:Int)=288 := by decide

#print axioms block_keeps_half
end LQG.SpinFoam.IntegerReggePhaseSieve
