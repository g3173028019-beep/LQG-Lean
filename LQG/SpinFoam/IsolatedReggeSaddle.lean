import LQG.SpinFoam.GenuineStationaryAction
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Quantitative isolation of true Lorentzian saddles in the coupled
coordinates. Since the gradient is complex, its real codomain has twice
the dimension of the chart: no surjective real inverse is asserted. -/
namespace LQG.SpinFoam.GroupHessian.CriticalConfiguration
open Complex Filter Set
open scoped Topology NNReal
noncomputable section
variable (S:CriticalConfiguration)
theorem real_hessian_injective(p:Face→ℝ)(cover:RapidityCover S.D.frame):Function.Injective (hessian (S.action p)):=by
  intro x y e;apply sub_eq_zero.mp
  apply (S.kernel_zero p (invariant_lock _ cover) (x-y) 0 _).1
  intro z;rw [map_sub,e,sub_self,map_zero];simp
set_option maxHeartbeats 450000 in
theorem gradient_gap(p:Face→ℝ)(cover:RapidityCover S.D.frame):
    ∃(U:Set LieDomain),U∈𝓝 0 ∧ ∃C:ℝ,0<C ∧ ∀x∈U,∀y∈U,
    ‖x-y‖≤C*‖fderiv ℝ (S.action p) x-fderiv ℝ (S.action p) y‖:=by
  let G:=fderiv ℝ (S.action p);let H:=hessian (S.action p)
  obtain ⟨K,Kp,lower⟩:=H.toLinearMap.injective_iff_antilipschitz.mp (S.real_hessian_injective p cover)
  have C1:ContDiffAt ℝ 1 G 0:=(S.action_smooth p).fderiv_right (by decide)
  have D:HasStrictFDerivAt G H 0:=C1.hasStrictFDerivAt_fderiv (by decide)
  let c:ℝ≥0:=(2*K)⁻¹
  have cp:0<c:=inv_pos.mpr (mul_pos (by norm_num) Kp)
  obtain ⟨U,mem,app⟩:=D.approximates_deriv_on_nhds (Or.inr cp)
  have kp:0<(K:ℝ):=Kp
  have ck:(K:ℝ)*(c:ℝ)=1/2:=by dsimp [c];push_cast;field_simp
  refine ⟨U,mem,2*K,by positivity,?_⟩
  intro x hx y hy
  let u:=G x-G y;let v:=H (x-y)
  have t:‖v‖≤‖u‖+‖u-v‖:=by
    calc _=‖u-(u-v)‖:=by simp
         _≤_:=norm_sub_le .. 
  have low:‖x-y‖≤(K:ℝ)*‖v‖:=lower.le_mul_norm (map_zero _) _
  have ap:‖u-v‖≤(c:ℝ)*‖x-y‖:=app x hx y hy
  have big:‖x-y‖≤(K:ℝ)*‖u‖+((K:ℝ)*(c:ℝ))*‖x-y‖:=by
    have a1:‖v‖≤‖u‖+(c:ℝ)*‖x-y‖:=t.trans (add_le_add_right ap ‖u‖)
    have a2:(K:ℝ)*‖v‖≤(K:ℝ)*(‖u‖+(c:ℝ)*‖x-y‖):=mul_le_mul_of_nonneg_left a1 kp.le
    exact (low.trans a2).trans_eq (by ring)
  rw [ck] at big
  change ‖x-y‖≤2*(K:ℝ)*‖u‖;linarith
theorem isolated_stationary(p:Face→ℝ)(h:StationaryData p S.D)(cover:RapidityCover S.D.frame):
    ∀ᶠ x:LieDomain in 𝓝 0,fderiv ℝ (S.action p) x=0 ↔ x=0:=by
  obtain ⟨U,mem,C,_,gap⟩:=S.gradient_gap p cover
  filter_upwards [mem] with x hx
  constructor
  · intro z;have t:=gap x hx 0 (mem_of_mem_nhds mem)
    rw [z,S.action_gradient_zero p h,sub_self,norm_zero,mul_zero,sub_zero] at t
    exact norm_eq_zero.mp (le_antisymm t (norm_nonneg _))
  · rintro rfl;exact S.action_gradient_zero p h
#print axioms gradient_gap
#print axioms isolated_stationary
end
end LQG.SpinFoam.GroupHessian.CriticalConfiguration
