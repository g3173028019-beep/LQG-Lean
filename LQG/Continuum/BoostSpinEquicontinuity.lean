import LQG.Continuum.BoostStackHessian
import LQG.Continuum.BoostContractiveWord
/-! Uniform continuity at the identity after one Casimir weight.
No uniform-in-spin bound on higher rapidity derivatives is assumed. -/
noncomputable section
open Filter Finset
open scoped Topology
namespace LQG.Continuum.BoostJet
open HanFace
theorem strand_diff_small (j:ℕ)(g:ℝ)(xs:List Insertion) {ε:ℝ}(he:0<ε):
    ∀ᶠ r:ℝ in 𝓝 0,‖strandShape j g xs r-1‖≤ε:=by
  let P:=wordTrace (n:=j+1) (by omega) g xs
  have h:Tendsto P.val (𝓝 0) (𝓝 1):=by rw [←(strand_at_zero (n:=j+1) (by omega) g xs).1];exact (P.d 0).continuousAt
  exact (Metric.tendsto_nhds.mp h ε he).mono (fun _ hr=>by simpa [dist_eq_norm,P,strandShape] using hr.le)
theorem uniformly_casimir_small (g:ℝ)(xs:List Insertion) {ε:ℝ}(he:0<ε):
    ∀ᶠ r:ℝ in 𝓝 0,∀j:ℕ, ‖strandShape j g xs r-1‖≤ε*(cas (j+1):ℝ):=by
  obtain ⟨K,hK⟩:=exists_nat_gt (2/ε)
  have f:∀ᶠ r:ℝ in 𝓝 0,∀j∈range K, ‖strandShape j g xs r-1‖≤ε:=(eventually_all_finset (range K)).mpr (fun j _=>strand_diff_small j g xs he)
  filter_upwards [f] with r h
  intro j
  have hc: max (j:ℝ) 1≤(cas (j+1):ℝ):=by unfold cas;push_cast;apply max_le <;> nlinarith
  by_cases hj:j < K
  · apply (h j (mem_range.mpr hj)).trans;exact le_mul_of_one_le_right he.le ((le_max_right ..).trans hc)
  · have hk:(K:ℝ)≤j:=by exact_mod_cast Nat.le_of_not_gt hj
    have hw:=word_bound (n:=j+1) (by omega) r g xs
    change ‖strandShape j g xs r‖≤1 at hw
    calc ‖strandShape j g xs r-1‖ ≤ ‖strandShape j g xs r‖+‖(1:ℂ)‖:=norm_sub_le .. 
        _ ≤ 2:=by rw [norm_one];linarith
        _ ≤ ε*(cas (j+1):ℝ):=by have h2:2/ε≤(cas (j+1):ℝ):=hK.le.trans (hk.trans ((le_max_left ..).trans hc));exact (by simpa [mul_comm] using (div_le_iff₀ he).mp h2)
#print axioms uniformly_casimir_small
end LQG.Continuum.BoostJet
