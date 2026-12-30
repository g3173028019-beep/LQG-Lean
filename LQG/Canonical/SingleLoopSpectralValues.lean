import LQG.Canonical.SingleLoopDiscreteSpectrum
import LQG.Canonical.SingleLoopUniformGap
/-! Every actual nonzero eigenstate of the full Hamiltonian carries a
real radicand energy at least 17/638. The quadratic-form expectation is
identified with the unbounded operator, not inferred just from the
eigenvalues of the auxiliary compact inverse. -/
namespace LQG.Canonical.SingleLoop.Resolvent
noncomputable section
open FullForm FormGraph
open scoped InnerProductSpace LinearPMap
attribute [local instance] kInner outInner aInner sInner
theorem energy_pair(β:ℝ)(v:(A β).domain):
    inner ℂ (A β v) (v:K)=(energy β (wave (v:K)):ℂ):=by
  obtain ⟨f,rfl⟩:=FormOperator.lift_surj (data β) v
  let z:space β:=ContinuousLinearMap.adjoint (𝕜:=ℂ) (E:=space β) (F:=K) (data β).incl f
  have w:=weak_eq β f z
  change inner ℂ z z=inner ℂ f (B β f) at w
  rw [FormOperator.eval,FormOperator.lift_val,inner_sub_left]
  change inner ℂ f (B β f)-inner ℂ (B β f) (B β f)=_
  rw [←w,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K]
  have n:=norm_eq β z
  change ‖z‖^2=‖B β f‖^2+energy β (wave (B β f)) at n
  have n' : ‖z‖^2-‖B β f‖^2=energy β (wave (B β f)):=by linarith only [n]
  change (Complex.ofReal ‖z‖)^2 - (Complex.ofReal ‖B β f‖)^2 = Complex.ofReal (energy β (wave (B β f)))
  simpa only [Complex.ofReal_sub,Complex.ofReal_pow] using congrArg Complex.ofReal n'
theorem operator_bound(β:ℝ)(v:(A β).domain):17*‖(v:K)‖^2≤638*(inner ℂ (A β v) (v:K)).re:=by
  rw [energy_pair,Complex.ofReal_re]
  obtain ⟨f,rfl⟩:=FormOperator.lift_surj (data β) v
  let z:space β:=ContinuousLinearMap.adjoint (𝕜:=ℂ) (E:=space β) (F:=K) (data β).incl f
  have h:=explicit_gap β (wave_sq _) (summable_of_graph β z)
  rw [mass_wave] at h;exact h
theorem eigenvalue_real_pos(β:ℝ)(r:ℂ){u:K}(hu:u∈eig β r)(nz:u≠0):r.im=0 ∧ (17/638:ℝ)≤r.re:=by
  obtain ⟨hd,he⟩:=(FormOperator.eig_iff (data β) r u).mp hu
  have e:=energy_pair β ⟨u,hd⟩
  have d:=operator_bound β ⟨u,hd⟩
  rw [he,inner_smul_left,inner_self_eq_norm_sq_to_K] at e d
  change (starRingEnd ℂ) r * (Complex.ofReal ‖u‖)^2 = Complex.ofReal (energy β (wave u)) at e
  change 17*‖u‖^2≤638*((starRingEnd ℂ) r*(Complex.ofReal ‖u‖)^2).re at d
  have nn : ((‖u‖:ℂ)^2)=((‖u‖^2:ℝ):ℂ):=(Complex.ofReal_pow ..).symm
  rw [nn] at e d
  have i:=congrArg Complex.im e
  simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.conj_im,mul_zero,zero_add] at i
  simp only [Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,Complex.conj_re,mul_zero,sub_zero] at d
  have positive:0<‖u‖^2:=sq_pos_of_pos (norm_pos_iff.mpr nz)
  constructor
  · exact neg_eq_zero.mp ((mul_eq_zero.mp i).resolve_right positive.ne')
  · by_contra! neg;nlinarith only [d,mul_pos (sub_pos.mpr neg) positive]
#print axioms energy_pair
#print axioms operator_bound
#print axioms eigenvalue_real_pos
end
end LQG.Canonical.SingleLoop.Resolvent
