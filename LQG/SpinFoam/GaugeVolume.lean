import LQG.SpinFoam.VertexFiniteness
import LQG.SpinFoam.HilbertFace

/-! Why the removed fifth Haar integration cannot be reinstated. All ten
*complex* propagators respect a common change of frame; releasing the fixed
frame contributes the noncompact Haar volume. This is not a spin-sum/bubble
divergence. -/
namespace LQG.SpinFoam
open MeasureTheory Set Complex
open scoped ENNReal
noncomputable section

def groupFace (γ : ℝ) (D : Boundary) (X : Tet → Frame) (e : Face) : ℂ :=
  (coherentPhase γ * ((D.twoSpin e:ℂ)+1)) *
    ∫ u, chartDensity γ (D.twoSpin e) (X e.val.1) (X e.val.2) (D.source e) (D.sink e) u

theorem groupFace_fixed (γ : ℝ) (D : Boundary) (G : Fin 4 → Frame) (e : Face) :
    groupFace γ D (fixLast G) e = propagator γ D G e := by
  unfold groupFace propagator weightedFace
  rw [integral_const_mul]

theorem groupFace_covariant (γ : ℝ) (D : Boundary) (W : Frame) (X : Tet → Frame) (e : Face) :
    groupFace γ D (fun i => W*X i) e = groupFace γ D X e := by
  unfold groupFace
  rw [coherent_face_left_gauge _ _ _ _ _ _ _ (D.source_norm e) (D.sink_norm e)]

def freeFrames (G : Fin 4 → Frame) (W : Frame) : Tet → Frame := Fin.lastCases W G

theorem freeFrames_translated (G : Fin 4 → Frame) (W : Frame) :
    freeFrames ((fun _ => W)*G) W = (fun i => W*fixLast G i) := by
  funext a
  induction a using Fin.lastCases with
  | last => simp only [freeFrames,fixLast,Fin.lastCases_last,mul_one]
  | cast i => simp [freeFrames,fixLast]

def absFrameIntegral (γ : ℝ) (D : Boundary) (W : Frame) : ℝ≥0∞ :=
  ∫⁻ G, ‖∏ e, groupFace γ D (freeFrames G W) e‖ₑ ∂gaugeHaar

theorem basepoint_independence (γ : ℝ) (D : Boundary) (W : Frame) :
    absFrameIntegral γ D W = absFrameIntegral γ D 1 := by
  have : gaugeHaar.IsHaarMeasure := by unfold gaugeHaar; infer_instance
  unfold absFrameIntegral
  let f := fun G : Fin 4 → Frame => ‖∏ e, groupFace γ D (freeFrames G W) e‖ₑ
  change (∫⁻ G, f G ∂gaugeHaar) = _
  rw [← lintegral_mul_left_eq_self f (fun _ => W)]
  apply lintegral_congr
  intro G
  unfold f
  rw [freeFrames_translated]
  simp only [groupFace_covariant]
  rfl

theorem fixed_absolute_finite (γ : ℝ) (D : Boundary) : absFrameIntegral γ D 1 < ⊤ := by
  change (∫⁻ G, ‖∏ e, groupFace γ D (fixLast G) e‖ₑ ∂gaugeHaar) < ⊤
  simp_rw [groupFace_fixed]
  exact (hasFiniteIntegral_iff_eNorm.mp (vertex_absolutely_convergent γ D).hasFiniteIntegral)

theorem gauge_orbit_volume (γ : ℝ) (D : Boundary) :
    (∫⁻ W, absFrameIntegral γ D W ∂LightlikePort.SL2C.haar) = absFrameIntegral γ D 1 * ⊤ := by
  simp_rw [basepoint_independence γ D]
  rw [lintegral_const,LightlikePort.SL2C.haar_univ]

theorem divergence_if_nonzero (γ : ℝ) (D : Boundary) (hne : absFrameIntegral γ D 1 ≠ 0) :
    (∫⁻ W, absFrameIntegral γ D W ∂LightlikePort.SL2C.haar) = ⊤ := by
  rw [gauge_orbit_volume,ENNReal.mul_top hne]

#print axioms groupFace_covariant
#print axioms gauge_orbit_volume
#print axioms divergence_if_nonzero
end
end LQG.SpinFoam
