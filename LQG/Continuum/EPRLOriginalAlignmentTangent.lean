import LQG.Continuum.EPRLOriginalRealLoss

namespace LQG.Continuum.EPRLOriginalAlignmentTangent
noncomputable section
open LQG.SpinFoam
open LQG.Continuum.EPRLOriginalRealLoss
open LQG.Continuum.EPRLOriginalSpinAction (unitRay unitRay_is_unit)
open Complex Filter
open scoped Topology ComplexConjugate

def projectAlong (a xi:Spinor):Spinor := scale (herm a xi/(sizeSq a:ℂ)) a
def transversePart (a xi:Spinor):Spinor := scale (areaDet a xi/(sizeSq a:ℂ)) (antipode a)
def alignedUnit (a xi:Spinor):Spinor := unitRay (projectAlong a xi)

/-- Exact two-column complex spinor resolution for the original wedge. -/
theorem project_transverse_decomposition (a xi:Spinor) (ha:a≠(0,0)) :
    xi=projectAlong a xi+transversePart a xi := by
  have hs:(sizeSq a:ℂ)≠0:=by exact_mod_cast (sizeSq_pos ha).ne'
  apply Prod.ext <;>
    simp only [projectAlong,transversePart,scale,herm,areaDet,antipode,Prod.fst_add,Prod.snd_add] <;>
    field_simp [hs] <;>
    simp only [sizeSq,ofReal_add,normSq_eq_conj_mul_self] <;> ring

theorem unitRay_eq_of_unit (z:Spinor) (h:sizeSq z=1) :
    unitRay z=z := by
  simp [unitRay,h,scale]

theorem unitRay_differentiable (z:Spinor) (hz:z≠(0,0)) :
    DifferentiableAt ℝ unitRay z := by
  have hs : DifferentiableAt ℝ sizeSq z := by
    unfold sizeSq
    simp only [normSq_apply]
    fun_prop
  have hSqrt := ((Real.hasDerivAt_sqrt (sizeSq_pos hz).ne').differentiableAt).comp z hs
  have hC : DifferentiableAt ℝ (fun w:Spinor=>(Real.sqrt (sizeSq w):ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z hSqrt
  have inv : DifferentiableAt ℝ (fun w:Spinor=>((Real.sqrt (sizeSq w):ℝ):ℂ)⁻¹) z :=
    hC.inv (by exact_mod_cast (Real.sqrt_pos.2 (sizeSq_pos hz)).ne')
  unfold unitRay scale
  exact (inv.mul differentiableAt_fst).prodMk (inv.mul differentiableAt_snd)

/-- An arbitrary first-order tangent to the actual original alignment
constraint is represented by a true nearby unit-normal aligned curve,
with the SAME basepoint and derivative. This is the differential
alignment step needed before differentiating the original mixed/group
stationarity equations; no first-order change of the common transported
ray is made. -/
theorem actual_alignment_tangent_retract {a xi:ℝ→Spinor}
    (ha:ContDiffAt ℝ 2 a 0) (hx:ContDiffAt ℝ 2 xi 0)
    (hnz:a 0≠(0,0)) (hu:∀ᶠ t in 𝓝 0,sizeSq (xi t)=1)
    (hdet0:areaDet (a 0) (xi 0)=0)
    (hdet1:deriv (fun t=>areaDet (a t) (xi t)) 0=0) :
    let xiA := fun t=>alignedUnit (a t) (xi t)
    xiA 0=xi 0 ∧ HasDerivAt xiA (deriv xi 0) 0 ∧
      (∀ᶠ t in 𝓝 0,sizeSq (xiA t)=1 ∧ ∃ c:ℂ,xiA t=scale c (a t)) := by
  let p := fun t=>projectAlong (a t) (xi t)
  let d := fun t=>areaDet (a t) (xi t)
  let s := fun t=>sizeSq (a t)
  let q := fun t=>d t/(s t:ℂ)
  let v := fun t=>antipode (a t)
  let r := fun t=>transversePart (a t) (xi t)
  have hn : (s 0:ℂ)≠0 := by dsimp [s]; exact_mod_cast (sizeSq_pos hnz).ne'
  have hd : HasDerivAt d 0 0 := by
    have ht:=((det_smooth ha hx).differentiableAt (by norm_num)).hasDerivAt
    rwa [hdet1] at ht
  have hs : HasDerivAt (fun t=>((s t:ℝ):ℂ)) ((deriv s (0:ℝ):ℝ):ℂ) 0 :=
    ((spin_size_smooth ha).differentiableAt (by norm_num)).hasDerivAt.ofReal_comp
  have hd0 : d 0=0 := hdet0
  have hq : HasDerivAt q 0 0 := by
    have ht:=hd.div hs hn
    convert ht using 1
    simp [hd0]
  have hq0 : q 0=0 := by simp [q,hd0]
  have hv1:=((antipode_smooth ha).fst.differentiableAt (by norm_num)).hasDerivAt
  have hv2:=((antipode_smooth ha).snd.differentiableAt (by norm_num)).hasDerivAt
  have hr1:=hq.mul hv1
  have hr2:=hq.mul hv2
  have hr : HasDerivAt r 0 0 := by
    change HasDerivAt (fun t=>(q t*(v t).1,q t*(v t).2)) 0 0
    convert hr1.prodMk hr2 using 1 <;> simp [hq0] <;> rfl
  have hpEq : p =ᶠ[𝓝 0] fun t=>xi t-r t := by
    filter_upwards [ha.continuousAt.eventually_ne hnz] with t ht
    have h:=project_transverse_decomposition (a t) (xi t) ht
    change xi t=p t+r t at h
    exact (eq_sub_iff_add_eq.mpr h.symm)
  have hp : HasDerivAt p (deriv xi 0) 0 := by
    have h:=((hx.differentiableAt (by norm_num)).hasDerivAt.sub hr).congr_of_eventuallyEq hpEq
    simpa using h
  have hp0:p 0=xi 0 := by
    have h:=hpEq.self_of_nhds
    change p 0=xi 0-r 0 at h
    rw [show r 0=(0:Spinor) by simp [r,transversePart,hdet0,scale],sub_zero] at h
    exact h
  have hu0:sizeSq (xi 0)=1:=hu.self_of_nhds
  have hx0:xi 0≠(0,0) := by
    intro h
    rw [h] at hu0
    simp [sizeSq] at hu0
  have huA0 : unitRay (p 0)=xi 0 := by rw [hp0,unitRay_eq_of_unit _ hu0]
  have hU := unitRay_differentiable (xi 0) hx0
  have hCompP := hU.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp hp0.symm
  have hCompX := hU.hasFDerivAt.comp_hasDerivAt 0 (hx.differentiableAt (by norm_num)).hasDerivAt
  have hunitEq:(unitRay ∘ xi)=ᶠ[𝓝 0] xi := hu.mono (fun t ht=>unitRay_eq_of_unit _ ht)
  have hDer := (hCompX.congr_of_eventuallyEq hunitEq.symm).deriv
  have hPDer : HasDerivAt (unitRay ∘ p) (deriv xi 0) 0 := hCompP.congr_deriv hDer.symm
  refine ⟨huA0,hPDer,?_⟩
  have hpNZ : p 0≠(0,0) := hp0 ▸ hx0
  filter_upwards [hp.continuousAt.eventually_ne hpNZ] with t ht
  refine ⟨unitRay_is_unit ht,?_⟩
  refine ⟨((Real.sqrt (sizeSq (p t)):ℝ):ℂ)⁻¹ * (herm (a t) (xi t)/(sizeSq (a t):ℂ)),?_⟩
  unfold alignedUnit unitRay projectAlong scale
  apply Prod.ext <;> simp [p,projectAlong,scale] <;> ring

#print axioms project_transverse_decomposition
#print axioms actual_alignment_tangent_retract
end
end LQG.Continuum.EPRLOriginalAlignmentTangent
