import LQG.SpinFoam.HaarCriticalSupport

/-! Actual four-frame Haar integration of the spinor-integrated vertex
against an arbitrary fixed integrable complex window (including any bounded
finite-measure cutoff). Its unrescaled high-spin limit vanishes, while the
isolated fixed Regge frames have explicit nonzero demodulated limits. The
unweighted constant function is not an admissible Haar window. -/
namespace LQG.SpinFoam.Laplace
open Complex Filter MeasureTheory MeasureTheory.Measure LightlikePort
open scoped Topology BigOperators
noncomputable section

def scaledBoundary (D:Boundary)(m:ℕ):Boundary:={D with twoSpin:=fun e=>D.twoSpin e*m}
def HaarFrameDensity (γ:ℝ)(D:Boundary)(m:ℕ)(G:Fin 4→Frame):ℂ:=∏ e,propagator γ (scaledBoundary D m) G e
private def frameDatum (D:Boundary)(G:Fin 4→Frame):VertexDatum:=
  ⟨fixLast G,fun _=>(1,0),fun _=>by simp,D.source,D.sink,D.source_norm,D.sink_norm,D.twoSpin⟩

theorem identify_frame_density (γ:ℝ)(D:Boundary)(m:ℕ)(G:Fin 4→Frame):
    HaarFrameDensity γ D m G=fixedIntegrated γ (frameDatum D G) m := by
  rw [fixedIntegrated_product]
  simp only [HaarFrameDensity,scaledBoundary,frameDatum,propagator,weightedFace,physicalFace,integral_const_mul]

theorem uniform_frame_density (γ:ℝ)(D:Boundary)(m:ℕ)(G:Fin 4→Frame):‖HaarFrameDensity γ D m G‖≤1 := by
  rw [HaarFrameDensity,norm_prod];exact Finset.prod_le_one₀ (fun _ _=>norm_nonneg _) (fun e _=>spin_dimension_cancels γ (scaledBoundary D m) G e)

def fixedIncident (i:Fin 4):Face:=⟨(i.castSucc,Fin.last 4),i.castSucc_lt_last⟩

theorem almost_every_frame_decays (γ:ℝ)(D:Boundary)(i:Fin 4) (hn:0<D.twoSpin (fixedIncident i)):
    ∀ᵐ G ∂gaugeHaar,Tendsto (fun m:ℕ=>HaarFrameDensity γ D m G) atTop (𝓝 0) := by
  let e:=fixedIncident i
  have hx:=generic_mismatch_ae (D.source_norm e) (D.sink_norm e)
  have ev:=Measure.quasiMeasurePreserving_eval (fun _:Fin 4=>SL2C.haar) i
  have H:∀ᵐ G ∂gaugeHaar,mismatch (G i) 1 (D.source e) (D.sink e)≠0:=
    ev.tendsto_ae.eventually (p:=fun X:Frame=>mismatch X 1 (D.source e) (D.sink e)≠0) hx
  filter_upwards [H] with G hG
  have meet:mismatch ((frameDatum D G).frame e.1.1) ((frameDatum D G).frame e.1.2)
      ((frameDatum D G).front e) ((frameDatum D G).back e)≠0 :=by
    simpa only [e,fixedIncident,frameDatum,fixLast,Fin.lastCases_castSucc,Fin.lastCases_last] using hG
  simpa only [identify_frame_density] using one_mismatched_face_kills γ (frameDatum D G) e hn meet

theorem finite_window_vertex_limit (γ:ℝ)(D:Boundary)(i:Fin 4) (hn:0<D.twoSpin (fixedIncident i))
    {W:(Fin 4→Frame)→ℂ} (hw:Integrable W gaugeHaar):
    Tendsto (fun m:ℕ=>∫G,W G*HaarFrameDensity γ D m G ∂gaugeHaar) atTop (𝓝 0) := by
  have meas(m:ℕ):AEStronglyMeasurable (fun G=>W G*HaarFrameDensity γ D m G) gaugeHaar := by
    apply hw.aestronglyMeasurable.mul
    exact (Finset.measurable_prod Finset.univ (fun e _=>propagator_measurable γ (scaledBoundary D m) e)).aestronglyMeasurable
  have bound(m:ℕ):∀ᵐ G ∂gaugeHaar,‖W G*HaarFrameDensity γ D m G‖ ≤‖W G‖:=Eventually.of_forall (fun G=>by
    rw [norm_mul];exact mul_le_of_le_one_right (norm_nonneg _) (uniform_frame_density ..))
  have lim:∀ᵐ G ∂gaugeHaar,Tendsto (fun m:ℕ=>W G*HaarFrameDensity γ D m G) atTop (𝓝 (0:ℂ)):=by
    filter_upwards [almost_every_frame_decays γ D i hn] with G hG;simpa using hG.const_mul (W G)
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (μ:=gaugeHaar) (fun G=>‖W G‖) meas hw.norm bound lim

#print axioms almost_every_frame_decays
#print axioms finite_window_vertex_limit
end
end LQG.SpinFoam.Laplace
