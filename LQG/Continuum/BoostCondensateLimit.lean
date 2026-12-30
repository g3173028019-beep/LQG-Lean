import LQG.Continuum.BoostCoherentBound
import LQG.Continuum.BoostSpinEquicontinuity
import LQG.Continuum.BoostStackMean
/-! The full all-occupation, all-spin spin-foam stack is coherently
asymptotic to the pure spin-half critical power, along *any* small-field
sequence. The high-spin Casimir budget is bounded in expectation and
enters times a modulus tending to zero, not as a presumed probability 0. -/
noncomputable section
open Finset Filter
open scoped Topology
namespace LQG.Continuum.BoostJet
open HanFace Transfer
def errBound (l:ℝ):ℝ:=1+|depletion l|+|excitationBound l|
theorem errBound_pos (l:ℝ):0<errBound l:=by unfold errBound;positivity
theorem bounded_mean_error {l:ℝ} (hl:0<l)(hs:(9:ℝ)^3<(4:ℝ)^8*l^5){m:ℕ}(hm:1 ≤ m):
    mean l (3*m+1) errors  ≤  errBound l:=by
  have hA:3 ≤ 3*m+1:=by omega
  have HC:=(half_condensate hA hl hs).2
  have HH:=expected_high_budget hA hl hs
  have E:mean l (3*m+1) errors=(m:ℝ)+(-1)*mean l (3*m+1) (halfOcc (by omega))+mean l (3*m+1) highBudget:=by
    unfold errors
    simp_rw [show ∀z:ℝ,(m:ℝ)-z=(m:ℝ)+(-1)*z by intro z;ring]
    rw [mean_add,mean_add,mean_scale,mean_const hA hl]
  rw [E];unfold errBound;push_cast at HC
  linarith [le_abs_self (depletion l),le_abs_self (excitationBound l),abs_nonneg (depletion l)]
theorem condensate_along {l:ℝ}(hl:0<l)(hs:(9:ℝ)^3<(4:ℝ)^8*l^5)
    (g:ℝ)(xs:List Insertion){r:ℕ→ℝ}(hr:Tendsto r atTop (𝓝 0)):
    Tendsto (fun m:ℕ=>(normalized (3*m+1) l g xs).val (r m)-(strandShape 0 g xs (r m))^m)
      atTop (𝓝 0):=by
  apply Metric.tendsto_nhds.mpr;intro ε hε
  let δ:=ε/(2*errBound l)
  have hp:=errBound_pos l
  have hd:0<δ:=by dsimp [δ];positivity
  filter_upwards [eventually_ge_atTop 1,hr.eventually (uniformly_casimir_small g xs hd),
    hr.eventually (strand_diff_small 0 g xs hd)] with m hm S H
  have A:3 ≤ 3*m+1:=by omega
  rw [dist_zero_right]
  calc _  ≤  mean l (3*m+1) (fun N=>‖packet N g xs (r m)-(strandShape 0 g xs (r m))^m‖):=
          normalized_mean_error A hl _ _ _ _
       _  ≤  mean l (3*m+1) (fun N=>δ*(errors N)):=mean_mono_on A hl (fun N hN=>packet_close hN _ _ _ hd.le (fun i _=>S i) H)
       _ = δ*mean l (3*m+1) errors:=mean_scale .. 
       _  ≤  δ*errBound l:=mul_le_mul_of_nonneg_left (bounded_mean_error hl hs hm) hd.le
       _ < ε:=by dsimp [δ];field_simp [hp.ne'];linarith
#print axioms condensate_along
end LQG.Continuum.BoostJet
