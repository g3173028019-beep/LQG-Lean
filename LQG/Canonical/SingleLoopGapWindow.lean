import LQG.Canonical.SingleLoopUniformGap
import LQG.Canonical.SingleLoopGap
/-! A two-sided analytic energy window for the actual attained minimum.
The upper bound comes from the normalized lowest nondegenerate Wilson
character. It is not an eigenvector: the unsquared Euclidean vertex
moves it into j=1. -/
namespace LQG.Canonical.SingleLoop.FullForm
noncomputable section
open Finset LQG.Kinematics
theorem seed_wave(n:ℕ):wave (b 0) n=if n=0 then 1 else 0:=by
  simp only [wave,twist,HilbertBasis.repr_apply_apply,orthonormal_iff_ite.mp b.orthonormal]
  by_cases h:n=0 <;>simp [h]
theorem row_zero(β:ℝ):q β (wave (b 0)) 0=(3/4)*lam β^2:=by
  simp only [q,R,lor,real0,imag0,seed_wave,ite_self,ite_false,Nat.one_ne_zero,mul_zero,zero_add,mul_one,norm_zero,zero_pow (by decide : 2≠0),add_zero,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  norm_num [L,spin,mul_comm,Real.sq_sqrt];left;nlinarith [Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)]
theorem row_one(β:ℝ):q β (wave (b 0)) 1=17/8:=by
  rw [q,R,real_succ,imag_succ]
  simp only [lor,seed_wave];norm_num [hop,spin,norm_mul,norm_neg]
theorem row_far(β:ℝ)(n:ℕ):q β (wave (b 0)) (n+2)=0:=by
  rw [q,R,real_succ,imag_succ];simp only [lor,seed_wave];simp
theorem trial(β:ℝ):energy β (wave (b 0))=3/4*lam β^2+17/8:=by
  have hs:Summable (q β (wave (b 0))):=(actual_domain β _).mpr (Diagonal.mode_mem b L 0)
  have e:=hs.sum_add_tsum_nat_add 2
  simp only [row_far,tsum_zero,add_zero,sum_range_succ,sum_range_zero,zero_add,row_zero,row_one] at e
  exact e.symm
theorem ground_window(β:ℝ):∃g:K,‖g‖=1 ∧ Summable (q β (wave g)) ∧
    17/638≤energy β (wave g) ∧ energy β (wave g)≤3/4*lam β^2+17/8 ∧
    ∀x:K,‖x‖=1→Summable (q β (wave x))→energy β (wave g)≤energy β (wave x):=by
  obtain ⟨g,n,h,_,m⟩:=ground_state β
  have low:=explicit_gap β (wave_sq g) h
  rw [mass_wave,n] at low
  have up:=m (b 0) (b.orthonormal.norm_eq_one _) ((actual_domain β _).mpr (Diagonal.mode_mem b L 0))
  rw [trial] at up;exact ⟨g,n,h,by linarith,up,m⟩
#print axioms trial
#print axioms ground_window
end
end LQG.Canonical.SingleLoop.FullForm
