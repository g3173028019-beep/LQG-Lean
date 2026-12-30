import LQG.Continuum.BoostStackHessian
/-! Closure of the normalized finite positive zero-field state sum in
the Bochner triangle bound; the fields within a packet remain complex. -/
noncomputable section
open Finset
open scoped BigOperators
namespace LQG.Continuum.BoostJet
open HanFace
theorem normalized_mean_error {A:ℕ} (hA:3 ≤ A){l:ℝ}(hl:0<l)(r g:ℝ)(xs:List Insertion)(w:ℂ):
    ‖(normalized A l g xs).val r-w‖ ≤ mean l A (fun N=>‖packet N g xs r-w‖):=by
  let Z:ℝ:=(HanFace.face l A).eval 1
  have hZ:0<Z:=positive_partition hl hA
  have hZc:(Z:ℂ)≠0:=by exact_mod_cast hZ.ne'
  have Zsum: (∑N∈states A,(weight l N:ℂ))=(Z:ℂ):=by exact_mod_cast (cutoff_partition l A).symm
  rw [actual_normalized]
  change ‖(∑N∈states A,(weight l N:ℂ)*packet N g xs r)/(Z:ℂ)-w‖ ≤ _
  have e: (∑N∈states A,(weight l N:ℂ)*packet N g xs r)/(Z:ℂ)-w=
      (∑N∈states A,(weight l N:ℂ)*(packet N g xs r-w))/(Z:ℂ):=by
    simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,Zsum]
    field_simp [hZc]
  rw [e,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hZ]
  apply div_le_div_of_nonneg_right _ hZ.le
  apply (norm_sum_le _ _).trans_eq;apply sum_congr rfl;intro N _;rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (positive_weight hl N),mul_comm]
#print axioms normalized_mean_error
end LQG.Continuum.BoostJet
