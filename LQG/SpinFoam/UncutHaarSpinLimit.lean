import LQG.SpinFoam.UniformFaceBound
import LQG.SpinFoam.FiniteWindowVertexLimit
import LQG.SpinFoam.ZeroSpinGauge

/-! Gauge-fixed Lorentzian EPRL: the actual complete ten-face density tends
to zero in L¹ of the **entire** four-frame Haar domain as boundary spins
grow. No cutoff in boosts or a compact test window. No rate or interchange
with an infinite internal face sum is asserted. -/
namespace LQG.SpinFoam.Magnetic
open Complex MeasureTheory Filter Finset LightlikePort Laplace
open scoped Topology BigOperators
noncomputable section

def zeroBoundary (D:Boundary):Boundary:={D with twoSpin:=fun _=>0}
def dominating (D:Boundary) (G:Fin 4→Frame):ℝ:=
  (∏_e:Face,(16:ℝ))*‖∏e:Face,propagator 0 (zeroBoundary D) G e‖

theorem dominating_integrable (D:Boundary):Integrable (dominating D) gaugeHaar :=
  (vertex_absolutely_convergent 0 (zeroBoundary D)).norm.const_mul _

theorem gauge_density_bound (γ:ℝ)(D:Boundary)(m:ℕ)(G:Fin 4→Frame):
    ‖HaarFrameDensity γ D m G‖ ≤ dominating D G :=by
  simp only [HaarFrameDensity,dominating,norm_prod,←prod_mul_distrib]
  apply Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _)
  intro e _
  rw [←groupFace_fixed 0,zero_face_modulus 0 _ _ _ rfl]
  have B:=face_dimension_free γ ((scaledBoundary D m).twoSpin e) ((fixLast G) e.1.1) ((fixLast G) e.1.2)
    ((scaledBoundary D m).source_norm e) ((scaledBoundary D m).sink_norm e)
  simpa only [propagator,weightedFace,integral_const_mul,physicalFace] using B

theorem uncut_L1_limit (γ:ℝ)(D:Boundary)(i:Fin 4)(hn:0 < D.twoSpin (fixedIncident i)):
    Tendsto (fun m:ℕ=>∫G,‖HaarFrameDensity γ D m G‖ ∂gaugeHaar) atTop (𝓝 0):=by
  have M(m:ℕ):AEStronglyMeasurable (fun G=>‖HaarFrameDensity γ D m G‖) gaugeHaar:=
    (Finset.measurable_prod univ (fun f _ =>propagator_measurable γ (scaledBoundary D m) f)).norm.aestronglyMeasurable
  have B(m:ℕ):∀ᵐ G ∂gaugeHaar,‖‖HaarFrameDensity γ D m G‖‖ ≤ dominating D G:=
    Eventually.of_forall fun G=>by rw [Real.norm_of_nonneg (norm_nonneg _)];exact gauge_density_bound .. 
  have Z:∀ᵐ G ∂gaugeHaar,Tendsto (fun m:ℕ=>‖HaarFrameDensity γ D m G‖) atTop (𝓝 0):=by
    filter_upwards [almost_every_frame_decays γ D i hn] with G hh;simpa using hh.norm
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (μ:=gaugeHaar) (dominating D) M (dominating_integrable _) B Z

theorem uncut_vertex_limit (γ:ℝ)(D:Boundary)(i:Fin 4)(hn:0 < D.twoSpin (fixedIncident i))(cross:ℕ):
    Tendsto (fun m:ℕ=>finiteVertex γ (scaledBoundary D m) cross) atTop (𝓝 0):=by
  apply squeeze_zero_norm (a:=fun m:ℕ=>∫G,‖HaarFrameDensity γ D m G‖ ∂gaugeHaar)
  · intro m
    simp only [finiteVertex,vertexAmplitude,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    exact norm_integral_le_integral_norm _
  · exact uncut_L1_limit γ D i hn

#print axioms dominating_integrable
#print axioms uncut_L1_limit
#print axioms uncut_vertex_limit
end
end LQG.SpinFoam.Magnetic
