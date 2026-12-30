import LQG.SpinFoam.ReggeHaarCoordinates
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Exact restricted Haar change of variables. The left measure is the genuine
SL₂(C) Haar, normalized in Bruhat coordinates as in PortBruhatHaar, not a
postulated flat measure on the Lie algebra. Right translates move the center
to every specified tetrahedron frame. -/
namespace LQG.SpinFoam.GroupHessian
open Complex Matrix MeasureTheory Set LightlikePort Filter
open scoped Topology ENNReal
noncomputable section
def nodeChart(q:C3):SL2C:=bruhat (brCoords q)
def nodeWeight(q:C3):ℝ := Real.exp (-4*(q 2).re)
def nodePatch(U:Set C3):Set SL2C:=bruhatCoords ⁻¹' (brCoords '' U)
theorem bru_coords_meas:Measurable bruhatCoords:=by unfold bruhatCoords;fun_prop
theorem bru_exp_continuous:Continuous brCoords:=continuous_iff_continuousAt.mpr (fun q=>(br_derivative q).continuousAt)
theorem nodePatch_meas {U:Set C3}(me:MeasurableSet U)(sub:U⊆chartStrip):MeasurableSet (nodePatch U):=
  bru_coords_meas (me.image_of_continuousOn_injOn bru_exp_continuous.continuousOn (chart_injective.mono sub))
theorem br_change_of_variables {U:Set C3}(me:MeasurableSet U)(sub:U⊆chartStrip)(F:SL2C→ℝ≥0∞):
    (∫⁻x in brCoords '' U,bruhatDensity x*F (bruhat x))=∫⁻q in U,ENNReal.ofReal (nodeWeight q)*F (nodeChart q):=by
  have changevar:=lintegral_image_eq_lintegral_abs_det_fderiv_mul volume me (fun q (_:q∈U)=>((br_derivative q).restrictScalars ℝ).hasFDerivWithinAt) (chart_injective.mono sub) (fun x=>bruhatDensity x*F (bruhat x))
  rw [changevar];apply setLIntegral_congr_fun me;intro q _
  simp only [←mul_assoc,bruhatDensity,←ENNReal.ofReal_mul (abs_nonneg _),density_ratio,nodeChart,nodeWeight]
theorem haar_patch {U:Set C3}(me:MeasurableSet U)(sub:U⊆chartStrip)(F:SL2C→ℝ≥0∞)(fm:Measurable F):
   (∫⁻g in nodePatch U,F g ∂haarC)=∫⁻q in U,ENNReal.ofReal (nodeWeight q)*F (nodeChart q):=by
  have pm:=nodePatch_meas me sub
  have im:=me.image_of_continuousOn_injOn bru_exp_continuous.continuousOn (chart_injective.mono sub)
  rw [←lintegral_indicator pm,lintegral_haarC (fm.indicator pm),←br_change_of_variables me sub F,←lintegral_indicator im]
  apply lintegral_congr_ae;filter_upwards [ae_bruhatDom 1] with x hx
  have same:bruhat x∈nodePatch U ↔ x∈brCoords '' U:=by change bruhatCoords (bruhat x)∈brCoords '' U ↔ _;rw [bruhatCoords_bruhat hx.1]
  by_cases k:x∈brCoords '' U
  · simp [same.mpr k,k]
  · have h : bruhat x∉nodePatch U := fun t=>k (same.mp t)
    simp [h,k]
theorem right_frame {U:Set C3}(me:MeasurableSet U)(sub:U⊆chartStrip)(X:SL2C)(F:SL2C→ℝ≥0∞)(fm:Measurable F):
   (∫⁻g in (fun h:SL2C=>h*X⁻¹) ⁻¹' nodePatch U,F g ∂haarC)=∫⁻q in U,ENNReal.ofReal (nodeWeight q)*F (nodeChart q*X):=by
  let W:=(fun h:SL2C=>h*X⁻¹) ⁻¹' nodePatch U
  have wm:MeasurableSet W:=(measurable_id.mul_const _) (nodePatch_meas me sub)
  rw [←haar_patch me sub (fun h=>F (h*X)) (fm.comp (measurable_id.mul_const X)),←lintegral_indicator (nodePatch_meas me sub),←lintegral_indicator wm]
  letI : haarC.IsMulRightInvariant:=by rw [haarC_eq_smul];infer_instance
  have mp:=measurePreserving_mul_right (μ:=haarC) X
  rw [←mp.lintegral_comp (fm.indicator wm)]
  apply lintegral_congr;intro g
  have eq:g*X∈W ↔ g∈nodePatch U:=by change (g*X)*X⁻¹∈nodePatch U ↔ _;simp
  by_cases k:g∈nodePatch U
  · simp [k,eq.mpr k]
  · have h:g*X∉W:=fun t=>k (eq.mp t)
    simp [k,h]
#print axioms haar_patch
#print axioms right_frame
end
end LQG.SpinFoam.GroupHessian
