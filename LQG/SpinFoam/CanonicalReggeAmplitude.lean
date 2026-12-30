import LQG.SpinFoam.GaugeAnchorExchange
import LQG.SpinFoam.CompleteLorentzReggeAsymptotic

/-! The theorem for the project’s public fixed-last-node vertexAmplitude,
including the exact nonzero canonical-Haar scalar and optional diagram
crossing sign. No physical face direction is reversed by gauge fixing. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open Complex Set Filter MeasureTheory Finset GroupHessian CriticalConfiguration LightlikePort Laplace Benchmark
open scoped ENNReal Topology
noncomputable section
theorem exact_density(γ:ℝ)(n m:ℕ)(X Y:Frame)(ξ η:Spinor)(u:ℂ):
    chartDensity γ (n*m) X Y ξ η u=integrand n m (γ*((n:ℝ)/2)) X Y ξ η (chart u):=by
  let x:Ends:=(transport X (chart u),transport Y (chart u))
  have l:γ*(((n*m:ℕ):ℝ)/2)=m*(γ*((n:ℝ)/2)):=by push_cast;ring
  have k:=multiply_kernel n m (γ*((n:ℝ)/2)) ξ η x
  change fieldK (n*m) _ ξ η x/↑(sizeSq x.1*sizeSq x.2)=fieldK n _ ξ η x^m*(↑((sizeSq x.1*sizeSq x.2)⁻¹):ℂ)
  rw [l,k,div_eq_mul_inv,Complex.ofReal_inv]
attribute [local irreducible] propag chartDensity exchange first integrand
theorem density_integral(γ:ℝ)(n m:ℕ)(X Y:Frame)(ξ η:Spinor):
    (∫u:ℂ,chartDensity γ (n*m) X Y ξ η u)=propag n m (γ*((n:ℝ)/2)) X Y ξ η:=
by unfold propag;exact integral_congr_ae (ae_of_all _ (exact_density γ n m X Y ξ η))
theorem density_edge(D:VertexDatum)(γ:ℝ)(m:ℕ)(G:FourFrames)(e:Face):
    propagator γ (scaledBoundary (labelData D) m) (exchange G) e=(coherentPhase γ*(↑(D.twoSpin e*m)+1))*propag (D.twoSpin e) m (shiftLabel γ 0 D e) (first G e.1.1) (first G e.1.2) (D.front e) (D.back e):=by
  change (∫u:ℂ,(coherentPhase γ*(↑(D.twoSpin e*m)+1))*chartDensity γ (D.twoSpin e*m) (fixLast (exchange G) e.1.1) (fixLast (exchange G) e.1.2) (D.front e) (D.back e) u)=_
  rw [integral_const_mul,density_integral,exchange_frame,exchange_frame,all_change]
  simp only [shiftLabel,add_zero]
attribute [local irreducible] propagator spinFactors bare4
theorem fixed_last_density(D:VertexDatum)(γ:ℝ)(m:ℕ)(G:FourFrames):
    HaarFrameDensity γ (labelData D) m (exchange G)=spinFactors γ D.twoSpin m*bare4 D (shiftLabel γ 0 D) m G:=by
  unfold HaarFrameDensity spinFactors bare4
  simp only [density_edge,prod_mul_distrib]
def haarConversion:ℂ:=(((haarNorm^4).toReal:ℝ):ℂ)
theorem haarConversion_ne:haarConversion≠0:=by
  unfold haarConversion haarNorm
  rw [←ENNReal.coe_pow,ENNReal.coe_toReal,Complex.ofReal_ne_zero]
  exact_mod_cast pow_ne_zero 4 haarScalarFactor_haarC_ne_zero
def physicalBoundary(γ:ℝ)(m:ℕ)(cross:ℕ):ℂ:=vertexAmplitude γ (scaledBoundary (labelData data) m) cross (vertex_absolutely_convergent _ _)
theorem canonical_conversion(γ:ℝ)(m:ℕ)(cross:ℕ):
    physicalBoundary γ m cross=(-1)^cross*haarConversion⁻¹*physicalSimplex γ m:=by
  have changeGauge:=exchange_gauge.integral_comp' (HaarFrameDensity γ (labelData data) m)
  simp_rw [fixed_last_density] at changeGauge
  rw [integral_const_mul] at changeGauge
  unfold physicalSimplex rawVertex;rw [normalized_four,integral_smul_measure,Complex.real_smul]
  unfold physicalBoundary vertexAmplitude
  change (-1:ℂ)^cross*(∫G,HaarFrameDensity γ (labelData data) m G ∂gaugeHaar)=_
  rw [←changeGauge];change _=(-1:ℂ)^cross*haarConversion⁻¹*(_*(haarConversion*_))
  field_simp [haarConversion_ne] <;>ring
theorem canonical_two_terms(γ:ℝ)(cross:ℕ):
    ∃a:Bool→ℂ,(∀o:Bool,a o≠0 ∧ (a o)^2=(↑Real.pi:ℂ)^44/(-(saddleMatrix (branchSaddle γ o) (shiftLabel γ 0 data))).det ∧ (branchSaddle γ o).fresnelWeight γ (a o)≠0) ∧
    Tendsto (fun m:ℕ=>(m:ℂ)^12*physicalBoundary γ m cross-
      ((-1:ℂ)^cross*haarConversion⁻¹)*16*(phaseBranch γ false^m*(branchSaddle γ false).fresnelWeight γ (a false)+phaseBranch γ true^m*(branchSaddle γ true).fresnelWeight γ (a true))) atTop (𝓝 0):=by
  obtain ⟨a,H,L⟩:=complete_two_terms γ
  have Q:=L.const_mul ((-1:ℂ)^cross*haarConversion⁻¹);rw [mul_zero] at Q
  refine ⟨a,H,Q.congr' ?_⟩;filter_upwards with m;rw [canonical_conversion];ring
#print axioms canonical_conversion
#print axioms canonical_two_terms
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
