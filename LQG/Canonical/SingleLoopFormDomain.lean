import LQG.Canonical.SingleLoopFullForm
import LQG.Canonical.SingleLoopOperatorCore
/-! The natural quadratic-form domain for the full positive one-loop
symmetrization, (1/2)(T T†+T† T) with T = T_E + (1+β²)L.
No Euclidean-only large-spin cancellation can remove the independent
real Lorentzian growth: the real Euclidean part is bounded while the
other part is relatively bounded by L. This is an equivalence, not a
choice of a small convenient test domain. -/
namespace LQG.Canonical.SingleLoop.FullForm
noncomputable section
open LQG.Kinematics
theorem sq_left {x:ℕ→ℂ} (h:sqsum x)(c:ℂ):sqsum (fun n=>c*x n):=by
  simpa only [sqsum,norm_mul,mul_pow] using h.mul_left (‖c‖^2)
theorem sq_add {x y:ℕ→ℂ} (hx:sqsum x)(hy:sqsum y):sqsum (fun n=>x n+y n):=by
  exact Summable.of_nonneg_of_le (fun n=>sq_nonneg _) (fun n=>norm_plus_sq _ _) ((hx.add hy).mul_left 2)
theorem real_sq {x:ℕ→ℂ} (hx:sqsum x):sqsum (realPart x):=by
  apply (summable_nat_add_iff (f:=fun n=>‖realPart x n‖^2) 1).mp
  apply Summable.of_nonneg_of_le (fun n=>sq_nonneg _) (real_bound x)
  exact (hx.add ((summable_nat_add_iff (f:=fun n=>‖x n‖^2) 2).mpr hx)).mul_left (9/8)
theorem imag_sq {x:ℕ→ℂ} (h:sqsum (lor x)):sqsum (imagPart x):=by
  apply (summable_nat_add_iff (f:=fun n=>‖imagPart x n‖^2) 1).mp
  apply Summable.of_nonneg_of_le (fun n=>sq_nonneg _) (imag_bound x)
  exact (h.add ((summable_nat_add_iff (f:=fun n=>‖lor x n‖^2) 2).mpr h)).mul_left 18
theorem lam_ne(β:ℝ):(lam β:ℂ)≠0:=by exact_mod_cast (show lam β≠0 by unfold lam;positivity)
theorem sq_iff_lor (β:ℝ){x:ℕ→ℂ} (hx:sqsum x):
    Summable (q β x) ↔ sqsum (lor x):=by
  constructor
  · intro h
    have hR:sqsum (R β x):=Summable.of_nonneg_of_le (fun n=>sq_nonneg _)
      (fun n=>by unfold q;linarith [sq_nonneg ‖imagPart x n‖]) h
    have hh:=sq_left (sq_add hR (sq_left (real_sq hx) (-1))) (lam β:ℂ)⁻¹
    convert hh using 1
    funext n
    have e:(lam β:ℂ)⁻¹*(R β x n+-1*realPart x n)=lor x n:=by
      unfold R;field_simp [lam_ne β];ring
    rw [e]
  · intro h
    exact (sq_add (real_sq hx) (sq_left h (lam β:ℂ))).add (imag_sq h)
theorem raw_domain (β:ℝ){x:ℕ→ℂ} (hx:sqsum x):
    Summable (fun n=>(‖fullRaw β x n‖^2+‖Td β x n‖^2)/2) ↔ sqsum (lor x):=by
  simpa only [symm_form] using sq_iff_lor β hx
theorem l2_iff(x:ℕ→ℂ):Memℓp x 2↔sqsum x:=by
  rw [memℓp_gen_iff (show 0<(2:ENNReal).toReal by norm_num)]
  norm_num [sqsum]
def wave(x:CharacterSpace.sector):ℕ→ℂ:=twist (CharacterSpace.basis.repr x)
theorem wave_sq(x:CharacterSpace.sector):sqsum (wave x):=by
  simpa only [wave,sqsum,twist_norm,HilbertBasis.repr_apply_apply] using (CharacterSpace.basis.hasSum_norm_inner_sq x).summable
theorem actual_domain (β:ℝ)(x:CharacterSpace.sector):
    Summable (q β (wave x)) ↔ x∈(Diagonal.op CharacterSpace.basis L).domain:=by
  rw [sq_iff_lor β (wave_sq x),Diagonal.weighted_domain,l2_iff]
  simp only [sqsum,lor,wave,norm_mul,twist_norm]
#print axioms sq_iff_lor
#print axioms raw_domain
#print axioms actual_domain
end
end LQG.Canonical.SingleLoop.FullForm
