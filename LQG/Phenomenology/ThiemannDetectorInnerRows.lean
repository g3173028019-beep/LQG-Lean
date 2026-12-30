import LQG.Phenomenology.ThiemannDetectorJacobian
import LQG.Phenomenology.ThiemannVolumeGlobalField

/-! # Evanescent branch of the full positive-energy volume rows
The exact integrated cosh ratio is tanh(kw)/k, controlling both the
large-k evanescence and the apparent small-k singularity in ζ(k). -/
namespace LQG.Phenomenology.ThiemannQuantum
open LQG.Phenomenology.FlatFLRW Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

def innerB(M:Model)(x:ℝ):ℝ:=π/2+arctan (M.γ*sin x)
def innerDen(M:Model)(x:ℝ):ℝ:=1+(M.γ*sin x)^2
def innerJac(M:Model)(x:ℝ):ℝ:=M.γ*cos x/innerDen M x
def innerTest(M:Model)(N x:ℝ):ℝ:=innerJac M x*cos (2*N*innerB M x)
def penetration(k x:ℝ):ℝ:=cosh (k*x)/cosh (k*wall)
def innerRow(M:Model)(N k:ℝ):ℝ:=∫x in Ioc (0:ℝ) wall,innerTest M N x*penetration k x

theorem wall_pos:0<wall:=by unfold wall;positivity
theorem inner_den_pos(M:Model)(x:ℝ):0 < innerDen M x:=by unfold innerDen;positivity
theorem innerB_D(M:Model)(x:ℝ):HasDerivAt (innerB M) (innerJac M x) x:=by
  have d:HasDerivAt (fun y:ℝ=>M.γ*sin y) (M.γ*cos x) x:=(hasDerivAt_sin x).const_mul _
  convert ((hasDerivAt_arctan _).comp x d).const_add (π/2) using 1 <;> first | rfl | (dsimp [innerB,innerJac,innerDen,Function.comp_def];ring)

theorem penetration_pos (k x:ℝ):0<penetration k x:=div_pos (cosh_pos _) (cosh_pos _)
theorem penetration_le {k x:ℝ}(p:0<k)(h:x∈Icc (0:ℝ) wall):penetration k x≤1:=by
  rw [penetration,div_le_one (cosh_pos _),cosh_le_cosh,abs_of_nonneg (mul_nonneg p.le h.1),abs_of_nonneg (mul_nonneg p.le wall_pos.le)]
  exact mul_le_mul_of_nonneg_left h.2 p.le
theorem penetration_mass {k:ℝ}(hk:0<k):
    (∫x in Ioc (0:ℝ) wall,penetration k x)=barrier k/k:=by
  let F:=fun x:ℝ=>sinh (k*x)/(k*cosh (k*wall))
  have d(x:ℝ):HasDerivAt F (penetration k x) x:=by
    convert (((hasDerivAt_id x).const_mul k).sinh.div_const (k*cosh (k*wall))) using 1 <;> first | rfl | (dsimp [F,penetration];field_simp [hk.ne',(cosh_pos _).ne'])
  have c:Continuous (penetration k):=by unfold penetration;fun_prop
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=wall) (fun x _=>d x) (c.intervalIntegrable ..)
  rw [intervalIntegral.integral_of_le wall_pos.le] at H
  rw [H];simp [F,barrier,Real.tanh_eq_sinh_div_cosh];field_simp

theorem coth_den_bound {k:ℝ}(hk:0<k):barrier k/k≤wall:=by
  rw [←penetration_mass hk]
  calc
    _≤∫_x in Ioc (0:ℝ) wall,(1:ℝ):=by
      apply integral_mono_of_nonneg (Eventually.of_forall (fun _=>(penetration_pos ..).le)) (continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
      exact penetration_le hk (Ioc_subset_Icc_self hx)
    _=wall:=by simp [intervalIntegral.integral_of_le,Real.volume_Ioc,wall_pos.le]

theorem calibrated_scale_cap {k:ℝ}(hk:0<k):modeScale k≤4*sqrt wall:=by
  rw [modeScale,leadingNorm,show 4/sqrt k*sqrt (barrier k)=4*(sqrt (barrier k)/sqrt k) by ring,←Real.sqrt_div (bar_pos hk).le]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (coth_den_bound hk)) (by norm_num)

theorem inner_test_bound(M:Model)(N x:ℝ):|innerTest M N x|≤M.γ:=by
  have q:1 ≤ innerDen M x:=by unfold innerDen;linarith [sq_nonneg (M.γ*sin x)]
  have j:|innerJac M x|≤M.γ:=by
    rw [innerJac,abs_div,abs_mul,abs_of_pos M.γ_pos,abs_of_pos (inner_den_pos ..),div_le_iff₀ (inner_den_pos ..)]
    exact mul_le_mul_of_nonneg_left ((abs_cos_le_one _).trans q) M.γ_pos.le
  rw [innerTest,abs_mul];exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans j

theorem physical_inner_bounds (M:Model)(N:ℝ){k:ℝ}(hk:0<k):
    |innerRow M N k|≤M.γ*wall ∧ k*|innerRow M N k|≤M.γ:=by
  have w:|innerRow M N k|≤M.γ*(barrier k/k):=by
    rw [←penetration_mass hk,←integral_const_mul,←Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    have c:Continuous (fun x:ℝ=>M.γ*penetration k x):=by unfold penetration;fun_prop
    apply integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _) (c.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    apply Eventually.of_forall;intro x
    simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (penetration_pos k x)]
    exact mul_le_mul_of_nonneg_right (inner_test_bound ..) (penetration_pos ..).le
  constructor
  · exact w.trans (mul_le_mul_of_nonneg_left (coth_den_bound hk) M.γ_pos.le)
  · calc k*|innerRow M N k|≤k*(M.γ*(barrier k/k)):=mul_le_mul_of_nonneg_left w hk.le
         _=M.γ*barrier k:=by field_simp
         _≤_:=mul_le_of_le_one_right M.γ_pos.le (Real.tanh_lt_one _).le

end
end LQG.Phenomenology.ThiemannQuantum
#print axioms LQG.Phenomenology.ThiemannQuantum.physical_inner_bounds
