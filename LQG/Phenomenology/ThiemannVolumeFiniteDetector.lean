import LQG.Phenomenology.ThiemannVolumeEveryClock

/-! # A bounded physical measurement survives the divergent volume mean
The same fixed spectral preparation has a definite large-|clock|
prediction for every finite volume detector. This uses its actual Haar
Fourier coefficients, not a conjectural asymptotic volume probability. -/
namespace LQG.Phenomenology.ThiemannQuantum
open LQG.Phenomenology.FlatFLRW MeasureTheory Filter Set
open scoped Topology
noncomputable section
local instance :Fact (0<Real.pi):=⟨Real.pi_pos⟩

theorem clock_glued_vanish (b y:ℝ)(l:Filter ℝ)(hl:l=atTop ∨ l=atBot):
    Tendsto (fun s:ℝ=>glued b s y) l (𝓝 0):=by
  have D(o:Bool)(t:ℝ):Tendsto (fun s:ℝ=>bandProfile b o s t) l (𝓝 0):=by
    let f:=fun k:ℝ=>((wallTrace b o t k/atten k:ℝ):ℂ)
    change Tendsto (bandAmp f) l (𝓝 0)
    rcases hl with rfl|rfl;exact (rect_decay f).1;exact (rect_decay f).2
  unfold glued;by_cases a:y≤1 <;> simp only [a,ite_true,ite_false] <;> exact D _ _

theorem clock_site_vanish (M:Model)(b:ℝ)(n:ℕ)(l:Filter ℝ)[l.IsCountablyGenerated]
    (hl:l=atTop ∨ l=atBot):Tendsto (fun s:ℝ=>actualTape (globalField M b s) n) l (𝓝 0):=by
  let j:ℤ:=-((n:ℤ)+1)
  let f:=fun (s:ℝ)(z:BCircle)=>AddCircle.fourier j z*globalField M b s z
  have H:Tendsto (fun s:ℝ=>∫ z:BCircle,f s z ∂bMeasure) l (𝓝 (∫_z:BCircle,(0:ℂ) ∂bMeasure)):=by
    apply tendsto_integral_filter_of_dominated_convergence (fun _=>fieldBound)
    · exact Eventually.of_forall (fun s=>((AddCircle.fourier j).continuous.measurable.mul (global_meas M b s)).aestronglyMeasurable)
    · apply Eventually.of_forall;intro s;apply Eventually.of_forall;intro z;dsimp [f]
      rw [norm_mul,Circle.norm_coe,one_mul];exact glued_bound .. 
    · exact integrable_const _
    · apply Eventually.of_forall;intro z
      simpa [f,globalField] using (clock_glued_vanish b (cotRadius M z) l hl).const_mul (AddCircle.fourier j z)
  simp only [integral_zero] at H
  simpa only [actualTape,coeff,AddCircle.fourierCoeff,smul_eq_mul,j,f,mul_zero] using H.const_mul (2*(Real.sqrt (LQG.Phenomenology.TRFourier.harmonic n):ℂ))

/-- Finitely many positive volume labels, unnormalised physical Born weight
(the fixed state norm does not depend on scalar time). -/
def detectorWeight (M:Model)(b:ℝ)(D:Finset ℕ)(s:ℝ):ℝ:=
  ∑n∈D,‖actualTape (globalField M b s) n‖^2

theorem finite_window_both_ends (M:Model)(b:ℝ)(D:Finset ℕ):
    Tendsto (detectorWeight M b D) atTop (𝓝 0) ∧ Tendsto (detectorWeight M b D) atBot (𝓝 0):=by
  have W(l:Filter ℝ)[l.IsCountablyGenerated](h:l=atTop ∨ l=atBot):Tendsto (detectorWeight M b D) l (𝓝 0):=by
    unfold detectorWeight;simpa using tendsto_finsetSum D (fun n _=>((clock_site_vanish M b n l h).norm).pow 2)
  exact ⟨W _ (Or.inl rfl),W _ (Or.inr rfl)⟩

end
end LQG.Phenomenology.ThiemannQuantum
#print axioms LQG.Phenomenology.ThiemannQuantum.finite_window_both_ends
