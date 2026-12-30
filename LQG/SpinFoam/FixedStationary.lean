import LQG.SpinFoam.NormalSaddles
import LQG.SpinFoam.BenchmarkAction
import LQG.SpinFoam.CoherentVertex

/-! Move a constructed stationary configuration to the four-group Haar
integration domain. The ten real-positive sizes, complete complex kernel
and CP¹ covector equations are transported directly, not only their norms. -/
namespace LQG.SpinFoam
open Complex Matrix Finset
noncomputable section

def gaugeData (W : Frame) (D : VertexDatum) : VertexDatum :=
  {D with frame := fun a => W*D.frame a,
          z := fun e => transport W⁻¹ (D.z e),
          nonzero := fun e => transport_ne_zero _ (D.nonzero e)}

theorem gauge_transport (W X : Frame) (z : Spinor) :
    transport (W*X) (transport W⁻¹ z)=transport X z := by
  rw [←transport_mul_frame,inv_mul_cancel_left]

theorem gauge_ratio (W : Frame) (D : VertexDatum) (e : Face) : faceRatio (gaugeData W D) e=faceRatio D e := by
  simp [faceRatio,lorentzRatio,gaugeData,gauge_transport]

theorem gauge_log (W : Frame) (D : VertexDatum) (e : Face) : logRatio (gaugeData W D) e=logRatio D e := by
  simp [logRatio,gaugeData,gauge_transport]

theorem gauge_phase (p : Face→ℝ) (W : Frame) (D : VertexDatum) :
    labelledVertex p (gaugeData W D)=labelledVertex p D := by
  simp [labelledVertex,labelledFace,gaugeData,gauge_transport]

theorem gauge_critical (W : Frame) (D : VertexDatum) (h : spinorCritical D) : spinorCritical (gaugeData W D) := by
  intro e w
  change tangentGap (W*D.frame e.val.1) (W*D.frame e.val.2) (transport W⁻¹ (D.z e)) w=0
  unfold tangentGap
  rw [gauge_transport,gauge_transport,transport_mul_frame W (D.frame e.val.1) w,transport_mul_frame W (D.frame e.val.2) w]
  exact h e (transport W w)

theorem gauge_solution (p : Face→ℝ) (W : Frame) (D : VertexDatum) (h : StationaryData p D) :
    StationaryData p (gaugeData W D) := by
  refine ⟨?_,gauge_critical W D h.spinor,h.rotation,h.boost⟩
  simp only [rate,gauge_ratio];exact h.maximal

def inGauge (D : VertexDatum) := gaugeData (D.frame (Fin.last 4))⁻¹ D
def stationaryFreeFrames (D : VertexDatum) : Fin 4→Frame := fun i => (inGauge D).frame i.castSucc

theorem fixed_configuration (D : VertexDatum) : fixLast (stationaryFreeFrames D)=(inGauge D).frame := by
  funext a
  induction a using Fin.lastCases with
  | last => rw [gaugeFixed];exact (inv_mul_cancel (D.frame (Fin.last 4))).symm
  | cast i => simp [fixLast,stationaryFreeFrames]

theorem normEquiv_gauge_iff (D E : VertexDatum) (W U : Frame) :
    normGaugeEquivalent (gaugeData W D) (gaugeData U E) ↔ normGaugeEquivalent D E := by
  simp only [normGaugeEquivalent,gaugeData,gauge_transport]

theorem benchmark_fixed (γ : ℝ) :
    StationaryData (shiftLabel γ 0 Benchmark.data) (inGauge Benchmark.data) ∧
    StationaryData (shiftLabel γ 0 Benchmark.data) (inGauge (parityData Benchmark.data)) ∧
    ¬normGaugeEquivalent (inGauge Benchmark.data) (inGauge (parityData Benchmark.data)) := by
  refine ⟨gauge_solution _ _ _ (Benchmark.stationary γ),gauge_solution _ _ _ (Benchmark.at_least_two γ).2.1,?_⟩
  intro h
  apply separate_parity_branches (Benchmark.stationary γ).spinor ?_
  · exact (normEquiv_gauge_iff _ _ _ _).mp h
  · let e : Face := ⟨(0,1),by decide⟩
    refine ⟨e,?_⟩
    intro hh
    have he := Benchmark.sinh_face_log e
    rw [hh,Real.sinh_zero,show Benchmark.sFace e=Benchmark.sBase from rfl] at he
    have hp : 0<Benchmark.sBase := by unfold Benchmark.sBase;positivity
    linarith

#print axioms fixed_configuration
#print axioms benchmark_fixed
end
end LQG.SpinFoam
