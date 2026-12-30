import LQG.Phenomenology.SolvableClockWDWPacketSampling
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Strong two-ended wave-operator matching on the actual volume lattice
Not just at each volume: the entire discrepancy tends to zero with one
positive power of N as an operator weight. Neither wave-packet component
by itself is assumed to have a finite volume moment. -/
namespace LQG.Phenomenology.ClockReturn.WDW
open LQG.Phenomenology.ClockReturn.Front LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.ClockReturn.Spectral LQG.Phenomenology.ClockReturn.Dirichlet LQG.Phenomenology.DensityWeyl Real Set Filter MeasureTheory
open scoped Topology
noncomputable section

def graphDifference {f:ℝ→ℂ}(F:ResolvedInput f)(s:ℝ)(n:ℕ):ℂ:=
  (count n:ℂ)*(((physicalBasis concrete_complete).repr (twist s (F.physical.toLp f))) n-farPair f s n)

theorem count_weight(n:ℕ):(siteWeight n)^2=count n:=by
  rw [siteWeight,Real.sq_sqrt (by positivity)];unfold count;push_cast;rfl

theorem bounded_graph_error {f:ℝ→ℂ}(F:ResolvedInput f)(s:ℝ)(n:ℕ):
    ‖graphDifference F s n‖^2≤(packetMoment f/(6*π))^2*(1/(count n)^3):=by
  rw [graphDifference,norm_mul,Complex.norm_real,Real.norm_of_nonneg (count_pos n).le,coordinate_of_evolved_packet]
  have h:=sampled_error F s n
  have b:=pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow];apply (mul_le_mul_of_nonneg_left b (sq_nonneg _)).trans_eq
  have hp:=count_pos n;have hw:=LQG.Phenomenology.DensityWeyl.weight_pos n
  unfold rowScale;rw [mul_pow,div_pow];simp only [one_pow,mul_pow,count_weight]
  field_simp [hp.ne',pi_ne_zero] <;> ring

theorem summable_graph_error {f:ℝ→ℂ}(F:ResolvedInput f)(s:ℝ):Summable (fun n=>‖graphDifference F s n‖^2):=by
  have z:Summable (fun n:ℕ=>1/(n:ℝ)^3):=Real.summable_one_div_nat_pow.mpr (by decide)
  have c:Summable (fun n=>1/(count n)^3):=by simpa only [count,Nat.cast_add,Nat.cast_one] using ((summable_nat_add_iff 1).mpr z)
  exact Summable.of_nonneg_of_le (fun _=>sq_nonneg _) (bounded_graph_error F s) (c.mul_left _)

theorem strong_sampled_matching {f:ℝ→ℂ}(F:ResolvedInput f):
    Tendsto (fun s=>∑'n,‖graphDifference F s n‖^2) atTop (𝓝 0) ∧
    Tendsto (fun s=>∑'n,‖graphDifference F s n‖^2) atBot (𝓝 0):=by
  have z:Summable (fun n:ℕ=>1/(n:ℝ)^3):=Real.summable_one_div_nat_pow.mpr (by decide)
  have c:Summable (fun n=>1/(count n)^3):=by simpa only [count,Nat.cast_add,Nat.cast_one] using ((summable_nat_add_iff 1).mpr z)
  have aux (l:Filter ℝ)(h:∀n,Tendsto (fun s=>latticePair f s n-farPair f s n) l (𝓝 0)):
      Tendsto (fun s=>∑'n,‖graphDifference F s n‖^2) l (𝓝 0):=by
    have e:=tendsto_tsum_of_dominated_convergence (c.mul_left ((packetMoment f/(6*π))^2))
       (f:=fun s n=>‖graphDifference F s n‖^2) (g:=fun _=>0) (𝓕:=l) ?_ ?_
    · simpa using e
    · intro n
      have p:=(((h n).const_mul (count n:ℂ)).norm.pow 2)
      simpa [graphDifference,coordinate_of_evolved_packet] using p
    · exact Eventually.of_forall fun s n=>by
        rw [Real.norm_of_nonneg (sq_nonneg _)];exact bounded_graph_error F s n
  exact ⟨aux _ (fun n=>(sample_at_both_ends F n).1),aux _ (fun n=>(sample_at_both_ends F n).2)⟩

end
end LQG.Phenomenology.ClockReturn.WDW
#print axioms LQG.Phenomenology.ClockReturn.WDW.strong_sampled_matching
