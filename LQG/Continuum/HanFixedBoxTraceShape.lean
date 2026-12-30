import LQG.Continuum.ClockUnweightedShape
import LQG.Continuum.HanThreeClockRigidity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! Original signed SL₂ Eq.(29) with arbitrary moving counterpressure,
real physical spatial box and an integer physical-time anchor.
A continuous positive edge density need not be a limit, even if it
has all the usual moment positivity. The obstruction concerns the raw
unweighted partition trace, not a normalized or matrix-element probe. -/
noncomputable section
open Filter Real MeasureTheory
open scoped Topology NNReal
namespace LQG.Continuum.HanBulk
theorem physical_cross_clock (a b c n m:ℕ)(hm:1≤m){t:ℝ}(tp:0<t)(g:ℝ)(h:ℝ≥0)(pressure:ℝ)(p q:ℕ):
 let Z:=boxClock a b c n m t g h pressure
 Z p^(q+1) ≤ Z 0^(q+1)*Z q^p:=by
 intro Z
 obtain ⟨L,P,E⟩:=actual_modes a b c n m hm tp g h pressure
 change (boxClock a b c n m t g h pressure p)^(q+1) ≤ _
 simpa only [Z,E,Nat.zero_add] using ClockTraceShape.cross_clock L P p q
theorem survives_regulation (a b c n:ℕ→ℕ){t:ℝ}(tp:0<t)(g:ℝ)(h:ℝ≥0)(press:ℕ→ℝ)
 (z:ℕ→ℝ)(lim:∀i,Tendsto (fun m=>boxClock (a m) (b m) (c m) (n m) m t g h (press m) i) atTop (𝓝 (z i)))(p q:ℕ):
 z p^(q+1) ≤ z 0^(q+1)*z q^p:=by
 apply le_of_tendsto_of_tendsto ((lim p).pow _) (((lim 0).pow _).mul ((lim q).pow _))
 filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
 exact physical_cross_clock _ _ _ _ m hm tp g h (press m) p q
/-- Example profile, NOT a prediction for Han's model. It has a
positive measure representation and hence all positive Hankel minors
of the ordinary Stieltjes moment Gram matrices. The 1,3,8 clocks
nevertheless rule it out, independently of an exponential energy shift. -/
theorem smeared_density (k:ℕ):
 (∫x:ℝ in 0..1,2*x^k)=2/((k:ℝ)+1):=by
 rw [intervalIntegral.integral_const_mul,integral_pow]
 simp [div_eq_mul_inv]
theorem no_uniform_smeared_edge (a b c n:ℕ→ℕ){t:ℝ}(tp:0<t)(g:ℝ)(h:ℝ≥0)(press:ℕ→ℝ)
 (b0:ℝ)(bp:0<b0):
 ¬ ∀i:ℕ,Tendsto (fun m=>boxClock (a m) (b m) (c m) (n m) m t g h (press m) i)
 atTop (𝓝 (2*b0^(i+1)/((i:ℝ)+2))):=by
 intro L
 have E:=survives_regulation a b c n tp g h press _ L 7 2
 norm_num at E
 have H:0<b0^24:=by positivity
 nlinarith only [E,H]
#print axioms survives_regulation
#print axioms no_uniform_smeared_edge
end LQG.Continuum.HanBulk
