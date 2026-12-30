import LQG.Continuum.EPRLNativeCommonCoherentProjector
import LQG.Continuum.EPRLNativeSmoothEigenPhase

/-! Actual coherent Hopf lift of the physical normalized tetra shape
chart in its COMMON reference rest coordinates. The same chosen
reference spinor is projected onto the actual recovered Pauli normal;
no independent microscopic phase is fitted to each incident simplex. -/
namespace LQG.Continuum.EPRLNativeCommonCoherentLift
noncomputable section
open LQG.SpinFoam
open LQG.Continuum.EPRLNativeClosureTransport (bloch_pauli_expansion)
open LQG.Continuum.EPRLOriginalRealLoss
open LQG.Continuum.EPRLNativeGramDefect (act_matrix_mul)
open LQG.Continuum.EPRLOriginalAlignmentTangent
open LQG.Continuum.EPRLOriginalSpinAction (dualBack dualBack_physical)
open Complex Matrix Filter
open scoped Topology Matrix BigOperators ComplexConjugate
set_option maxHeartbeats 400000

def commonCoherentLift (n:Fin 3→ℝ) (u0:Spinor):Spinor :=
  EPRLOriginalSpinAction.unitRay (act (normalProjector n) u0)

lemma projected_normal_C2 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x:E} {n:E→Fin 3→ℝ}
    (hn:∀ k,ContDiffAt ℝ 2 (fun t=>n t k) x) (u:Spinor) :
    ContDiffAt ℝ 2 (fun t=>act (normalProjector (n t)) u) x := by
  have hs (k:Fin 3) : ContDiffAt ℝ 2 (fun t=>(n t k:ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (hn k)
  have hp (a b:Fin 2) : ContDiffAt ℝ 2 (fun t=>normalProjector (n t) a b) x := by
    unfold normalProjector pauliNormal
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.sum_apply,Fin.sum_univ_three]
    exact contDiffAt_const.mul (contDiffAt_const.add
      ((((hs 0).mul contDiffAt_const).add ((hs 1).mul contDiffAt_const)).add
        ((hs 2).mul contDiffAt_const)))
  unfold act
  exact (((hp 0 0).mul contDiffAt_const).add ((hp 0 1).mul contDiffAt_const)).prodMk
    (((hp 1 0).mul contDiffAt_const).add ((hp 1 1).mul contDiffAt_const))

/-- From the actual smooth normalized common rest-frame normal,
construct its coherent spinor on the exact original reference phase.
At the base the old spinor itself is recovered; all nearby points
give exactly the original physical Pauli coordinates. -/
theorem actual_common_coherent_lift_chart {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x:E} {n:E→Fin 3→ℝ}
    (hn:∀ k,ContDiffAt ℝ 2 (fun t=>n t k) x)
    (hunit:∀ᶠ t in 𝓝 x,∑ k:Fin 3,(n t k)^2=1)
    (u0:Spinor) (hu:sizeSq u0=1) (hbase:∀ k,n x k=boundaryAxis k u0) :
    commonCoherentLift (n x) u0=u0 ∧
    ContDiffAt ℝ 2 (fun t=>commonCoherentLift (n t) u0) x ∧
    ∀ᶠ t in 𝓝 x,sizeSq (commonCoherentLift (n t) u0)=1 ∧
      ∀ k,boundaryAxis k (commonCoherentLift (n t) u0)=n t k := by
  let p:E→Spinor:=fun t=>act (normalProjector (n t)) u0
  have hp0:p x=u0 := by
    unfold p
    rw [show n x=(fun k=>boundaryAxis k u0) from funext hbase,
      normalProjector_reference u0 hu,ray_action,herm_self_size,hu,ofReal_one]
    simp [scale]
  have hpN:p x≠(0,0) := by rw [hp0];exact unit_nonzero hu
  have hpS:ContDiffAt ℝ 2 p x := projected_normal_C2 hn u0
  have hs : ContDiffAt ℝ 2 (fun t=>sizeSq (p t)) x :=
    (LQG.SpinFoam.GroupHessian.size_smooth.contDiffAt).comp x hpS
  have hRoot := hs.sqrt (sizeSq_pos hpN).ne'
  have hRootC:ContDiffAt ℝ 2 (fun t=>(Real.sqrt (sizeSq (p t)):ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hRoot
  have hi := hRootC.inv (by exact_mod_cast (Real.sqrt_pos.2 (sizeSq_pos hpN)).ne')
  refine ⟨?_,?_,?_⟩
  · change EPRLOriginalSpinAction.unitRay (p x)=u0
    rw [hp0,unitRay_eq_of_unit _ hu]
  · change ContDiffAt ℝ 2 (fun t=>EPRLOriginalSpinAction.unitRay (p t)) x
    unfold EPRLOriginalSpinAction.unitRay scale
    exact (hi.mul hpS.fst).prodMk (hi.mul hpS.snd)
  · filter_upwards [hunit,hpS.continuousAt.eventually_ne hpN] with t ht htN
    let u:=commonCoherentLift (n t) u0
    have hu' : sizeSq u=1 := EPRLOriginalSpinAction.unitRay_is_unit htN
    have hpfix : act (normalProjector (n t)) (p t)=p t := by
      unfold p
      rw [←act_matrix_mul,normalProjector_idempotent (n t) ht]
    have hfix : act (normalProjector (n t)) u=u := by
      unfold u commonCoherentLift EPRLOriginalSpinAction.unitRay
      rw [act_scale]
      change scale _ (act (normalProjector (n t)) (p t))=scale _ (p t)
      rw [hpfix]
    exact ⟨hu',coherent_normal_readback _ _ hu' hfix⟩

/-- When the real geometric chart has been matched in the common
reference frame, every incident native relative-Gram eigenray gives
exactly this same phase-preserving normalized projection. This proves
equality of actual coherent lifts rather than only equality of their
projective directions. -/
theorem alignedUnit_eq_common_lift (n:Fin 3→ℝ) (a u0:Spinor)
    (h:blochMatrix a=pauliNormal n):
    alignedUnit a u0=commonCoherentLift n u0 := by
  have hP:normalProjector n=(sizeSq a:ℂ)⁻¹ • rayMatrix a := by
    unfold normalProjector
    rw [←h]
    have hh: (1:Mat2)+blochMatrix a=((2:ℂ)/(sizeSq a:ℂ)) • rayMatrix a := by
      unfold blochMatrix
      abel
    rw [hh,smul_smul]
    congr 1
    ring
  unfold alignedUnit commonCoherentLift projectAlong
  congr 1
  rw [hP]
  apply Prod.ext <;> simp [rayMatrix,act,scale,Matrix.smul_apply,herm,div_eq_mul_inv] <;> ring

/-- Four actual face projections in the SAME common intrinsic
reference chart agree simultaneously, with the exact opposite
coherent orientation on the other glued side. No per-face SO(3)
frame rotation is introduced by this phase choice. -/
theorem actual_four_shared_coherent_lifts
    (n:Fin 4→Fin 3→ℝ) (a b u0:Fin 4→Spinor)
    (ha:∀ i,blochMatrix (a i)=pauliNormal (n i))
    (hb:∀ i,blochMatrix (b i)=pauliNormal (n i)) :
    ∀ i,dualBack (alignedUnit (b i) (u0 i))=dualBack (alignedUnit (a i) (u0 i)) := by
  intro i
  rw [alignedUnit_eq_common_lift (n i) (b i) (u0 i) (hb i),
    alignedUnit_eq_common_lift (n i) (a i) (u0 i) (ha i)]

#print axioms actual_common_coherent_lift_chart
#print axioms alignedUnit_eq_common_lift
#print axioms actual_four_shared_coherent_lifts
end
end LQG.Continuum.EPRLNativeCommonCoherentLift
