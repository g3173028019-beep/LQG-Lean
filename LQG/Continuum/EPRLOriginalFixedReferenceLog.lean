import LQG.Continuum.EPRLNativeMixedGroup
import LQG.Continuum.EPRLOriginalSpinAction

namespace LQG.Continuum.EPRLOriginalFixedReferenceLog
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLOriginalRealLoss
open LQG.Continuum.EPRLOriginalMixedProbe
open LQG.Continuum.EPRLOriginalSpinAction (localLogWedge)
open Complex Filter
open scoped Topology

/-- The full local coherent log keeps the reference denominator fixed
when the original continuous spin/normal/frame data vary. At integer
doubled spin its exponential recovers the original kernel normalized
by that SAME fixed physical reference, not a t-dependent phase. -/
def fixedReferenceLog (gamma j:ℝ) (K0:ℂ) (D:EndData):ℂ :=
  (2*j) • Complex.log (actualKernel gamma D/K0)

theorem fixed_reference_smooth (gamma:ℝ) (K0:ℂ) (j:ℝ) (D:EndData)
    (ha:D.1.1≠(0,0)) (hb:D.1.2≠(0,0))
    (hs:actualKernel gamma D/K0∈slitPlane):
    ContDiffAt ℝ 2 (fun p:ℝ×EndData=>fixedReferenceLog gamma p.1 K0 p.2) (j,D) := by
  have H:ContDiffAt ℝ 2 (fun p:ℝ×EndData=>actualKernel gamma p.2) (j,D) :=
    (actualKernel_smooth gamma D ha hb).comp (j,D) contDiffAt_snd
  have Q:ContDiffAt ℝ 2 (fun p:ℝ×EndData=>actualKernel gamma p.2/K0) (j,D) := by
    simp_rw [div_eq_mul_inv]
    exact H.mul contDiffAt_const
  have L:ContDiffAt ℝ 2 Complex.log (actualKernel gamma D/K0):=
    (Complex.contDiffAt_log (n:=2) hs).restrict_scalars ℝ
  have LH:ContDiffAt ℝ 2 (fun p:ℝ×EndData=>Complex.log (actualKernel gamma p.2/K0)) (j,D):=by
    convert L.comp (j,D) Q using 1
    rfl
  exact (contDiffAt_const.mul contDiffAt_fst).smul LH

theorem fixedReferenceLog_real (gamma j:ℝ) (K0:ℂ) (D:EndData)
    (hn:‖K0‖=1):
    (fixedReferenceLog gamma j K0 D).re=(localLogWedge gamma j D.1.1 D.1.2 D.2.1 D.2.2).re := by
  rw [actual_log_real]
  unfold fixedReferenceLog
  simp only [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.log_re,norm_div,hn,div_one]
  have H:=coherentKernel_normSq 1 (gamma/2) D.1.1 D.1.2 D.2.1 D.2.2
  change normSq (actualKernel gamma D)=_ at H
  rw [pow_one,normSq_eq_norm_sq] at H
  rw [←H,Real.log_pow]
  ring

/-- Exact complex first derivative of the fixed-reference original
full action along any actual local internal probe. The derivative is
the same one used in the original normalized moving probe, regardless
of the varying spin and boundary labels t. -/
theorem fixed_reference_probe_derivative (gamma j:ℝ) (K0:ℂ) (D W:EndData) {q:ℝ→EndData}
    (h0:q 0=D) (hW:HasDerivAt q W 0)
    (ha:D.1.1≠(0,0)) (hb:D.1.2≠(0,0))
    (hk:actualKernel gamma D≠0) (hr:K0≠0) (hs:actualKernel gamma D/K0∈slitPlane):
    HasDerivAt (fun s=>fixedReferenceLog gamma j K0 (q s))
      ((2*j) • (fderiv ℝ (actualKernel gamma) D W/actualKernel gamma D)) 0 := by
  let K:=actualKernel gamma
  have H: DifferentiableAt ℝ K D := (actualKernel_smooth gamma D ha hb).differentiableAt (by norm_num)
  have hK:=H.hasFDerivAt.comp_hasDerivAt_of_eq 0 hW h0.symm
  have hS: (K ∘ q) 0/K0∈slitPlane:=by change K (q 0)/K0∈slitPlane; rw [h0];exact hs
  have L:= (hK.div_const K0).clog_real hS
  have hL:HasDerivAt (fun s=>Complex.log (K (q s)/K0))
      (fderiv ℝ K D W/K D) 0 := by
    apply L.congr_deriv
    change (fderiv ℝ K D W/K0)/(K (q 0)/K0)=fderiv ℝ K D W/K D
    rw [h0]
    field_simp [hr,hk]
  exact hL.const_smul (2*j)

theorem fixed_reference_probe_formula (gamma j:ℝ) (K0:ℂ) (D W:EndData) {q:ℝ→EndData}
    (h0:q 0=D) (hW:HasDerivAt q W 0)
    (ha:D.1.1≠(0,0)) (hb:D.1.2≠(0,0))
    (hk:actualKernel gamma D≠0) (hr:K0≠0) (hs:actualKernel gamma D/K0∈slitPlane):
    (deriv (fun s=>fixedReferenceLog gamma j K0 (q s)) 0).im=probeFormula gamma (j,D,W) := by
  exact congrArg Complex.im (fixed_reference_probe_derivative gamma j K0 D W h0 hW ha hb hk hr hs).deriv

#print axioms fixed_reference_smooth
#print axioms fixedReferenceLog_real
#print axioms fixed_reference_probe_derivative
end
end LQG.Continuum.EPRLOriginalFixedReferenceLog
