import LQG.Continuum.EPRLOriginalRealLoss
import LQG.Continuum.EPRLNativeNodeClosure

namespace LQG.Continuum.EPRLNativeFullRealLoss
noncomputable section
open LQG.SpinFoam
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeNodeClosure
open LQG.Continuum.EPRLOriginalSpinAction (localLogWedge)
open LQG.Continuum.EPRLOriginalRealLoss
open Filter
open scoped Topology BigOperators

structure NativeReference (f:Flag) (hf:f∈nativeFlags) where
  z : Face→Spinor
  xi : Face→Spinor
  eta : Face→Spinor
  nonzero : ∀ e,z e≠(0,0)
  unitFront : ∀ e,sizeSq (xi e)=1
  unitBack : ∀ e,sizeSq (eta e)=1
  saturates : ∀ e,lorentzRatio (nativeFrame f hf e.val.1) (nativeFrame f hf e.val.2)
    (z e) (xi e) (eta e)=1
  angular : ∀ e v,tangentGap (nativeFrame f hf e.val.1) (nativeFrame f hf e.val.2) (z e) v=0
  closure : ∀ a k,(∑ e:Face,if e.val.1=a then physicalArea f e.val.1 e.val.2*boundaryAxis k (xi e)
      else if e.val.2=a then physicalArea f e.val.1 e.val.2*boundaryAxis k (eta e) else 0)=0

theorem native_reference_exists (f:Flag) (hf:f∈nativeFlags) : Nonempty (NativeReference f hf) := by
  obtain ⟨z,xi,eta,hface,hclose⟩:=actual_native_node_closure f hf
  exact ⟨⟨z,xi,eta,fun e=>(hface e).1,fun e=>(hface e).2.1,fun e=>(hface e).2.2.1,
    fun e=>(hface e).2.2.2.1,fun e=>(hface e).2.2.2.2,hclose⟩⟩

/-- Real variations of the FULL original native coherent vertex: the
same actual five frames and common CP1 ray for each wedge; all ten
independent continuous physical spins and all normalized endpoint
normals may fluctuate. No linearized matching or closure is assumed
on the variations. The only basepoint is the constructed true native
geometric critical datum. -/
structure VertexVariation {f:Flag} {hf:f∈nativeFlags} (R:NativeReference f hf) where
  frames : Tet→ℝ→Frame
  rays : Face→ℝ→Spinor
  front : Face→ℝ→Spinor
  back : Face→ℝ→Spinor
  spin : Face→ℝ→ℝ
  frames0 : ∀ i,frames i 0=nativeFrame f hf i
  rays0 : ∀ e,rays e 0=R.z e
  front0 : ∀ e,front e 0=R.xi e
  back0 : ∀ e,back e 0=R.eta e
  spin0 : ∀ e,spin e 0=physicalArea f e.val.1 e.val.2
  frameSmooth : ∀ i a b,ContDiffAt ℝ 2 (fun t=>(frames i t).val a b) 0
  raySmooth : ∀ e,ContDiffAt ℝ 2 (rays e) 0
  frontSmooth : ∀ e,ContDiffAt ℝ 2 (front e) 0
  backSmooth : ∀ e,ContDiffAt ℝ 2 (back e) 0
  spinSmooth : ∀ e,ContDiffAt ℝ 2 (spin e) 0
  unitFront : ∀ e,∀ᶠ t in 𝓝 0,sizeSq (front e t)=1
  unitBack : ∀ e,∀ᶠ t in 𝓝 0,sizeSq (back e t)=1

namespace VertexVariation
variable {f:Flag} {hf:f∈nativeFlags} {R:NativeReference f hf} (V:VertexVariation R)

def endA (e:Face) (t:ℝ):Spinor := transport (V.frames e.val.1 t) (V.rays e t)
def endB (e:Face) (t:ℝ):Spinor := transport (V.frames e.val.2 t) (V.rays e t)
def wedgeReal (gamma:ℝ) (e:Face) (t:ℝ):ℝ :=
  (localLogWedge gamma (V.spin e t) (V.endA e t) (V.endB e t) (V.front e t) (V.back e t)).re
def vertexReal (gamma:ℝ) (t:ℝ):ℝ := ∑ e:Face,V.wedgeReal gamma e t
def alignTangent (e:Face):Prop :=
  deriv (fun t=>areaDet (V.endA e t) (V.front e t)) 0=0 ∧
  deriv (fun t=>areaDet (V.endB e t) (antipode (V.back e t))) 0=0

theorem spin_positive (e:Face) : 0<V.spin e 0 := by
  rw [V.spin0]
  have h:0<physicalTriGram f e.val.1.val e.val.2.val :=
    (native_pair_data f hf e.val.1 e.val.2 e.property).1
  have hR:0<(physicalTriGram f e.val.1.val e.val.2.val:ℝ):=by exact_mod_cast h
  unfold physicalArea
  positivity

theorem ref_saturated (e:Face) :
    lorentzRatio (V.frames e.val.1 0) (V.frames e.val.2 0)
      (V.rays e 0) (V.front e 0) (V.back e 0)=1 := by
  rw [V.frames0,V.frames0,V.rays0,V.front0,V.back0]
  exact R.saturates e

theorem ray_nonzero (e:Face):V.rays e 0≠(0,0) := by rw [V.rays0]; exact R.nonzero e

theorem wedge_data (e:Face) :
    V.endA e 0≠(0,0) ∧ V.endB e 0≠(0,0) ∧
      areaDet (V.endA e 0) (V.front e 0)=0 ∧
      areaDet (V.endB e 0) (antipode (V.back e 0))=0 := by
  have hA:V.endA e 0≠(0,0):=transport_ne_zero _ (V.ray_nonzero e)
  have hB:V.endB e 0≠(0,0):=transport_ne_zero _ (V.ray_nonzero e)
  obtain ⟨ha,hb⟩:=(saturated_iff_aligned (V.frames e.val.1 0) (V.frames e.val.2 0)
    (V.ray_nonzero e) (V.unitFront e).self_of_nhds (V.unitBack e).self_of_nhds).mp (V.ref_saturated e)
  exact ⟨hA,hB,(det_zero_iff _ _ hA).2 ha,(det_zero_iff _ _ hB).2 hb⟩

theorem wedge_smooth (gamma:ℝ) (e:Face) : ContDiffAt ℝ 2 (V.wedgeReal gamma e) 0 := by
  obtain ⟨hA,hB,ha,hb⟩:=V.wedge_data e
  have hsA := transported_smooth (V.frameSmooth e.val.1) (V.raySmooth e)
  have hsB := transported_smooth (V.frameSmooth e.val.2) (V.raySmooth e)
  have hunit : ∀ᶠ t in 𝓝 0,sizeSq (antipode (V.back e t))=1 :=
    (V.unitBack e).mono fun t ht=>(sizeSq_antipode (V.back e t)).trans ht
  let A:=fun t=>projection (V.endA e t) (V.front e t)
  let B:=fun t=>projection (V.endB e t) (antipode (V.back e t))
  obtain ⟨hAs,hA0,hxs,_,_,_⟩ := actual_projection_log_data hsA (V.frontSmooth e) hA (V.unitFront e) ha
  obtain ⟨hBs,hB0,hys,_,_,_⟩ := actual_projection_log_data hsB (antipode_smooth (V.backSmooth e)) hB hunit hb
  have hAev : ∀ᶠ t in 𝓝 0,A t≠0 := hAs.continuousAt.eventually_ne (by rw [hA0];norm_num)
  have hBev : ∀ᶠ t in 𝓝 0,B t≠0 := hBs.continuousAt.eventually_ne (by rw [hB0];norm_num)
  have hEq: V.wedgeReal gamma e =ᶠ[𝓝 0]
      (fun t=>V.spin e t*(Real.log (A t)+Real.log (B t))) := by
    filter_upwards [hAev,hBev] with t hAt hBt
    rw [wedgeReal,actual_log_real,wedgeRatio,Real.log_mul hAt hBt]
  exact ((V.spinSmooth e).mul (hxs.add hys)).congr_of_eventuallyEq hEq

theorem wedge_nonpositive (gamma:ℝ) (e:Face) :
    iteratedDeriv 2 (V.wedgeReal gamma e) 0≤0 := by
  obtain ⟨hA,hB,ha,hb⟩:=V.wedge_data e
  have hsA := transported_smooth (V.frameSmooth e.val.1) (V.raySmooth e)
  have hsB := transported_smooth (V.frameSmooth e.val.2) (V.raySmooth e)
  have he:=original_wedge_real_hessian gamma (V.spinSmooth e) hsA hsB (V.frontSmooth e)
    (V.backSmooth e) hA hB (V.unitFront e) (V.unitBack e) ha hb
  change iteratedDeriv 2 (fun t=>(localLogWedge gamma (V.spin e t) (V.endA e t) (V.endB e t) (V.front e t) (V.back e t)).re) 0≤0
  simp only [endA,endB]
  rw [he]
  change -2*V.spin e 0*(Complex.normSq (deriv (fun t=>areaDet (V.endA e t) (V.front e t)) 0)/sizeSq (V.endA e 0)+
    Complex.normSq (deriv (fun t=>areaDet (V.endB e t) (antipode (V.back e t))) 0)/sizeSq (V.endB e 0))≤0
  have nA:=Complex.normSq_nonneg (deriv (fun t=>areaDet (V.endA e t) (V.front e t)) 0)
  have nB:=Complex.normSq_nonneg (deriv (fun t=>areaDet (V.endB e t) (antipode (V.back e t))) 0)
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith [V.spin_positive e])
    (add_nonneg (div_nonneg nA (sizeSq_pos hA).le) (div_nonneg nB (sizeSq_pos hB).le))

theorem wedge_loss_zero (gamma:ℝ) (e:Face) :
    iteratedDeriv 2 (V.wedgeReal gamma e) 0=0 ↔ V.alignTangent e :=
  original_frame_ray_loss_kernel gamma (V.spinSmooth e) (V.spin_positive e)
    (V.frameSmooth e.val.1) (V.frameSmooth e.val.2) (V.raySmooth e)
    (V.frontSmooth e) (V.backSmooth e) (V.ray_nonzero e) (V.unitFront e) (V.unitBack e) (V.ref_saturated e)

/-- Exact loss of the full original ten-face vertex; the zero set is
precisely all original linearized alignments, with all physical spin
and normal variables allowed to vary. -/
theorem original_full_vertex_loss (gamma:ℝ) :
    iteratedDeriv 2 (V.vertexReal gamma) 0≤0 ∧
      (iteratedDeriv 2 (V.vertexReal gamma) 0=0 ↔ ∀ e,V.alignTangent e) := by
  unfold vertexReal
  rw [iteratedDeriv_fun_sum (fun e _=>V.wedge_smooth gamma e)]
  refine ⟨Finset.sum_nonpos (fun e _=>V.wedge_nonpositive gamma e),?_⟩
  constructor
  · intro hn e
    have h:= (Finset.sum_eq_zero_iff_of_nonpos (fun e _=>V.wedge_nonpositive gamma e)).mp hn e (Finset.mem_univ e)
    exact (V.wedge_loss_zero gamma e).mp h
  · intro h
    exact Finset.sum_eq_zero (fun e _=>(V.wedge_loss_zero gamma e).mpr (h e))
end VertexVariation

#print axioms native_reference_exists
#print axioms VertexVariation.original_full_vertex_loss
end
end LQG.Continuum.EPRLNativeFullRealLoss
