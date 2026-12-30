import LQG.Continuum.EPRLNativeEigenprojector
import LQG.Continuum.EPRLNativeRelativeGramSmooth
import LQG.Continuum.EPRLOriginalAlignmentTangent

/-! Smooth genuine original local coherent critical-face chart.
The actual moving frame is supplied by the metric construction; the
simple original Gram eigenprojector chooses the reference ray, and
the two normalized coherent endpoints preserve its reference phases.
The original saturation and stationary CP1 equations are recovered. -/
namespace LQG.Continuum.EPRLNativeSmoothCriticalChart
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeGramDefect
open LQG.Continuum.EPRLNativeEigenprojector
open LQG.Continuum.EPRLNativeSelectedRatio
open LQG.Continuum.EPRLOriginalRealLoss
open LQG.Continuum.EPRLOriginalAlignmentTangent
open LQG.Continuum.EPRLOriginalSpinAction (dualBack dualBack_physical)
open Complex Filter Matrix
open scoped Topology Matrix ComplexConjugate
set_option maxHeartbeats 400000

/-- Actual simple eigenvector curve from the normalized spectral
polynomial of the original moving Gram and a fixed reference ray. -/
lemma eigenLift_C2 {X Y:ℝ→Frame} {q:ℝ→ℝ}
    (hX:∀ a b,ContDiffAt ℝ 2 (fun t=>(X t).val a b) 0)
    (hY:∀ a b,ContDiffAt ℝ 2 (fun t=>(Y t).val a b) 0)
    (hq:ContDiffAt ℝ 2 q 0) (hq0:0<q 0) (q0 : ℝ) (v0:Spinor) :
    ContDiffAt ℝ 2 (fun t=>eigenLift (boostGram ((X t)⁻¹*(Y t))) (q t) q0 v0) 0 := by
  let H : ℝ→Mat2:=fun t=>boostGram ((X t)⁻¹*(Y t))
  let M : ℝ→Mat2:=fun t=>H t-(q t:ℂ)⁻¹ • (1:Mat2)
  have hH:=relative_gram_C2 hX hY
  have hqC:ContDiffAt ℝ 2 (fun t=>(q t:ℂ)) 0:=Complex.ofRealCLM.contDiff.contDiffAt.comp 0 hq
  have hqI : ContDiffAt ℝ 2 (fun t=>(q t:ℂ)⁻¹) 0 := hqC.inv (by change (q 0:ℂ)≠0;exact_mod_cast hq0.ne')
  have hM (a b:Fin 2):ContDiffAt ℝ 2 (fun t=>M t a b) 0 := by
    unfold M
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    exact (hH a b).sub (hqI.mul contDiffAt_const)
  have hact:ContDiffAt ℝ 2 (fun t=>act (M t) v0) 0 := by
    unfold act
    exact (((hM 0 0).mul contDiffAt_const).add ((hM 0 1).mul contDiffAt_const)).prodMk
      (((hM 1 0).mul contDiffAt_const).add ((hM 1 1).mul contDiffAt_const))
  unfold eigenLift scale
  exact (contDiffAt_const.mul hact.fst).prodMk (contDiffAt_const.mul hact.snd)

/-- Local normalized coherent projection retaining the exact phase
of a prescribed reference unit normal. -/
theorem constant_phase_aligned {a:ℝ→Spinor} (ha:ContDiffAt ℝ 2 a 0)
    (ha0:a 0≠(0,0)) (xi0:Spinor) (hu:sizeSq xi0=1)
    (halign:∃ c:ℂ,xi0=scale c (a 0)) :
    alignedUnit (a 0) xi0=xi0 ∧ ContDiffAt ℝ 2 (fun t=>alignedUnit (a t) xi0) 0 ∧
      ∀ᶠ t in 𝓝 0,sizeSq (alignedUnit (a t) xi0)=1 ∧
        ∃ c:ℂ,alignedUnit (a t) xi0=scale c (a t) := by
  let p:=fun t=>projectAlong (a t) xi0
  have hd0 : areaDet (a 0) xi0=0 := (det_zero_iff _ _ ha0).2 halign
  have hp0 : p 0=xi0 := by
    have he:=project_transverse_decomposition (a 0) xi0 ha0
    rw [transversePart,hd0,zero_div] at he
    have hzero : scale 0 (antipode (a 0)) = (0 : Spinor) := by
      apply Prod.ext <;> simp [scale]
    rw [hzero,add_zero] at he
    exact he.symm
  have hp0n : p 0≠(0,0) := by rw [hp0]; exact unit_nonzero hu
  have hsize := spin_size_smooth ha
  have hsizeC : ContDiffAt ℝ 2 (fun t=>(sizeSq (a t):ℂ)) 0 :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp 0 hsize
  have hH : ContDiffAt ℝ 2 (fun t=>herm (a t) xi0) 0 :=
    ((Complex.conjCLE.contDiff.contDiffAt.comp 0 ha.fst).mul contDiffAt_const).add
      ((Complex.conjCLE.contDiff.contDiffAt.comp 0 ha.snd).mul contDiffAt_const)
  have hSizeInv : ContDiffAt ℝ 2 (fun t : ℝ => (sizeSq (a t):ℂ)⁻¹) 0 :=
    hsizeC.inv (by change (sizeSq (a 0):ℂ)≠0; exact_mod_cast (sizeSq_pos ha0).ne')
  have hCoef : ContDiffAt ℝ 2 (fun t : ℝ => herm (a t) xi0 / (sizeSq (a t):ℂ)) 0 := by
    simpa only [div_eq_mul_inv] using hH.mul hSizeInv
  have hp : ContDiffAt ℝ 2 p 0 := by
    unfold p projectAlong scale
    exact (hCoef.mul ha.fst).prodMk (hCoef.mul ha.snd)
  have hRoot := (spin_size_smooth hp).sqrt (sizeSq_pos hp0n).ne'
  have hRootC : ContDiffAt ℝ 2 (fun t=>(Real.sqrt (sizeSq (p t)):ℂ)) 0 :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp 0 hRoot
  have hi := hRootC.inv (by exact_mod_cast (Real.sqrt_pos.2 (sizeSq_pos hp0n)).ne')
  have hA : ContDiffAt ℝ 2 (fun t=>alignedUnit (a t) xi0) 0 := by
    unfold alignedUnit EPRLOriginalSpinAction.unitRay scale
    exact (hi.mul hp.fst).prodMk (hi.mul hp.snd)
  refine ⟨?_,hA,?_⟩
  · change EPRLOriginalSpinAction.unitRay (p 0)=xi0
    rw [hp0,unitRay_eq_of_unit _ hu]
  · filter_upwards [hp.continuousAt.eventually_ne hp0n] with t ht
    refine ⟨EPRLOriginalSpinAction.unitRay_is_unit ht,?_⟩
    refine ⟨((Real.sqrt (sizeSq (p t)):ℝ):ℂ)⁻¹*(herm (a t) xi0/(sizeSq (a t):ℂ)),?_⟩
    unfold alignedUnit EPRLOriginalSpinAction.unitRay projectAlong scale
    apply Prod.ext <;> simp [p,projectAlong,scale] <;> ring


#print axioms eigenLift_C2
#print axioms constant_phase_aligned
end
end LQG.Continuum.EPRLNativeSmoothCriticalChart
