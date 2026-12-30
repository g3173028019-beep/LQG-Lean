import LQG.Canonical.ADMDensityRegular
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! A compact-support theorem for **genuinely integrated** lapse
Hamiltonians, not a definition of the bracket by a local formula. -/
namespace LQG.Canonical.ADMVariation
open Matrix Vendor.Lightlike Filter Topology MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem param_slice (F:ℝ→V3→ℝ) (x:V3) (h:ContDiffAt ℝ 1 F.uncurry (0,x)) :
    fderiv ℝ (fun s=>F s x) 0=(fderiv ℝ F.uncurry (0,x)).comp
      ((ContinuousLinearMap.id ℝ ℝ).prod (0:ℝ→L[ℝ]V3)) := by
  have inc:HasFDerivAt (fun s:ℝ=>(s,x)) ((ContinuousLinearMap.id ℝ ℝ).prod (0:ℝ→L[ℝ]V3)) 0 :=
    (hasFDerivAt_id 0).prodMk (hasFDerivAt_const x 0)
  exact ((h.differentiableAt (by norm_num)).hasFDerivAt.comp 0 inc).fderiv

theorem compact_jet_integral (μ:Measure V3) [Measure.IsAddHaarMeasure μ] (F:ℝ→V3→ℝ)
    {K:Set V3} (k:IsCompact K) (h:∀ x,ContDiffAt ℝ 1 F.uncurry (0,x))
    (outside:∀ s x,x∉K→F s x=0) :
    HasDerivAt (fun s=>∫ x,F s x ∂μ) (∫ x,deriv (fun s=>F s x) 0 ∂μ) 0 := by
  let U:Set ℝ:={s|∀ x∈K,ContDiffAt ℝ 1 F.uncurry (s,x)}
  have ev:U∈𝓝 0:=k.eventually_forall_of_forall_eventually (P:=fun s x=>ContDiffAt ℝ 1 F.uncurry (s,x))
    (fun x _=>(h x).eventually (by simp))
  have reg:ContDiffOn ℝ 1 F.uncurry (U ×ˢ K) := fun p hp=>(hp.1 p.2 hp.2).contDiffWithinAt
  have raw:=(hasFDerivAt_integral_of_contDiffOn (μ:=μ) (s:=K) (f:=F) ev k k.measure_ne_top (by rfl) reg).hasDerivAt
  have continuous' : Continuous (fun x=>fderiv ℝ (fun s=>F s x) 0) := by
    simp_rw [fun x=>param_slice F x (h x)]
    apply continuous_iff_continuousAt.2; intro x
    have inc : ContinuousAt (fun y:V3=>((0:ℝ),y)) x := continuousAt_const.prodMk continuousAt_id
    exact (((h x).continuousAt_fderiv (by norm_num)).comp (f:=fun y:V3=>((0:ℝ),y)) inc).clm_comp continuousAt_const
  have i : IntegrableOn (fun x=>fderiv ℝ (fun s=>F s x) 0) K μ :=
    continuous'.continuousOn.integrableOn_of_subset_isCompact k k.measurableSet (by rfl) k.measure_ne_top
  rw [ContinuousLinearMap.integral_apply i 1] at raw
  have L (s:ℝ): (∫ x in K,F s x ∂μ)=∫x,F s x ∂μ :=setIntegral_eq_integral_of_forall_compl_eq_zero (outside s)
  have R : (∫ x in K,deriv (fun s=>F s x) 0 ∂μ)=∫x,deriv (fun s=>F s x) 0 ∂μ :=by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero;intro x hx
    rw [show (fun s=>F s x)=(fun _=>0) from funext (fun s=>outside s x hx)];simp
  simpa only [fderiv_apply_one_eq_deriv,L,R] using raw

def action (μ:Measure V3) (N:V3→ℝ) (g P:Tensor) := ∫ x,N x*H g P x ∂μ

theorem hamiltonian_jet_integral (μ:Measure V3) [Measure.IsAddHaarMeasure μ] (N:V3→ℝ)
    (hn:ContDiff ℝ 1 N) (cn:HasCompactSupport N) (g P:family) (hg:∀x,joint 3 g (0,x))
    (hp:∀x,joint 1 P (0,x)) (hd:∀x,0<(g 0 x).det) :
    HasDerivAt (fun s=>action μ N (g s) (P s))
      (∫ x,N x*deriv (fun s=>H (g s) (P s) x) 0 ∂μ) 0 := by
  let F:=fun s x=>N x*H (g s) (P s) x
  have reg (x:V3): ContDiffAt ℝ 1 (fun z:Param=>H (g z.1) (P z.1) z.2) (0,x) := joint_density (hg x) (hp x) (hd x)
  have Fs (x:V3):ContDiffAt ℝ 1 F.uncurry (0,x) :=
    ((hn.comp contDiff_snd).contDiffAt).mul (reg x)
  have apart (s:ℝ) (x:V3) (hx:x∉tsupport N) : F s x=0 := by
    simp [F,image_eq_zero_of_notMem_tsupport hx]
  have jet (x:V3):deriv (fun s=>F s x) 0=N x*deriv (fun s=>H (g s) (P s) x) 0 := by
    have r:DifferentiableAt ℝ (fun s=>H (g s) (P s) x) 0 := ((reg x).differentiableAt (by norm_num)).comp 0
      (f:=fun s:ℝ=>(s,x)) (differentiableAt_id.prodMk (differentiableAt_const x))
    exact (r.hasDerivAt.const_mul (N x)).deriv
  simpa only [action,F,jet] using compact_jet_integral μ F cn Fs apart

#print axioms hamiltonian_jet_integral
end
end LQG.Canonical.ADMVariation
