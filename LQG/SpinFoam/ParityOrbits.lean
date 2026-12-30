import LQG.SpinFoam.ParityVertex

/-! Independently varying the central sign of any frame, common left gauge,
and the complex scale of each projective integration spinor preserve its
two endpoint lengths up to exactly the same positive factor. The constructed
nonzero-rapidity parity mate is therefore genuinely inequivalent. -/
namespace LQG.SpinFoam
open Complex Matrix
open scoped ComplexConjugate
noncomputable section

def centralFrame (b : Bool) : Frame := if b then -1 else 1

theorem central_transport_size (b : Bool) (z : Spinor) :
    sizeSq (transport (centralFrame b) z)=sizeSq z := by
  cases b <;> simp [centralFrame,transport,sizeSq]

theorem gauge_projective_norm (X W : Frame) (b : Bool) (c : ℂ) (z : Spinor) :
    sizeSq (transport ((W*X)*centralFrame b) (scale c (transport W⁻¹ z))) =
      normSq c*sizeSq (transport X z) := by
  rw [transport_mul_frame,central_transport_size,transport_scale,sizeSq_scale,
    ←transport_mul_frame,inv_mul_cancel_left]

structure EquivWitness (D E : VertexDatum) where
  gauge : Frame
  signs : Tet → Bool
  chartScale : Face → ℂ
  nonzero : ∀ e,chartScale e≠0
  frames : ∀ a,E.frame a=(gauge*D.frame a)*centralFrame (signs a)
  spinors : ∀ e,E.z e=scale (chartScale e) (transport gauge⁻¹ (D.z e))

theorem normGauge_of_witness {D E : VertexDatum} (W : EquivWitness D E) :
    normGaugeEquivalent D E := by
  intro e
  refine ⟨normSq (W.chartScale e),normSq_pos.mpr (W.nonzero e),?_,?_⟩
  all_goals rw [W.frames,W.spinors,gauge_projective_norm]

theorem inequivalent_stationary_mate {p : Face→ℝ} {D : VertexDatum} (h : StationaryData p D)
    (hb : ∃ e,logRatio D e≠0) :
    StationaryData p (parityData D) ∧ ¬Nonempty (EquivWitness D (parityData D)) := by
  refine ⟨paired_stationary p D h,?_⟩
  rintro ⟨W⟩
  exact separate_parity_branches h.spinor hb (normGauge_of_witness W)

#print axioms gauge_projective_norm
#print axioms inequivalent_stationary_mate
end
end LQG.SpinFoam
