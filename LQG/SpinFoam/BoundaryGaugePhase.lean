import LQG.SpinFoam.FiniteFoamWeights

/-! Explicit boundary Hopf-lift phase covariance of a real Lorentzian
4-simplex, including all ten magnetic insertions and four Haar integrations.
A coherent vertex alone is not a function of ten/five sets of unoriented rays. -/
namespace LQG.SpinFoam.Magnetic
open Complex MeasureTheory Finset Edge
open scoped ComplexConjugate
noncomputable section

theorem antipode_scale_factor (b:ℂ)(ξ:Spinor): antipode (scale b ξ)=scale (conj b) (antipode ξ):=by
  simp [antipode,scale]
theorem reverse_scale_factor (b:ℂ)(ξ:Spinor): reverseRay (scale b ξ)=scale (conj b) (reverseRay ξ):=by
  simp [reverseRay,scale]

theorem chart_bihomogeneous (γ:ℝ)(n:ℕ)(X Y:Frame)(ξ η:Spinor)(a b:ℂ)(z:ℂ):
  chartDensity γ n X Y (scale a ξ) (scale b η) z=(a*b)^n*chartDensity γ n X Y ξ η z:=by
  unfold chartDensity eprlIntegrand coherentKernel angular
  rw [herm_scale_right,antipode_scale_factor,herm_scale_left,conj_conj]
  simp only [div_pow,mul_pow];ring

theorem change_face_rays (γ:ℝ)(D E:Boundary)(a b:Face→ℂ)
    (hn:∀f,E.twoSpin f=D.twoSpin f)(hξ:∀f,E.source f=scale (a f) (D.source f))(hη:∀f,E.sink f=scale (b f) (D.sink f))
    (G:Fin 4→Frame)(f:Face):propagator γ E G f=(a f*b f)^(D.twoSpin f)*propagator γ D G f:=by
  simp only [propagator,weightedFace,hn f,hξ f,hη f,chart_bihomogeneous,integral_const_mul];ring

theorem vertex_gauge_phase (p γ:ℝ)(D E:Boundary)(a b:Face→ℂ)
    (hn:∀f,E.twoSpin f=D.twoSpin f)(hξ:∀f,E.source f=scale (a f) (D.source f))(hη:∀f,E.sink f=scale (b f) (D.sink f))(cross:ℕ):
  adjustedVertex p γ E cross=(∏f,(a f*b f)^(D.twoSpin f))*adjustedVertex p γ D cross:=by
  have H:allDim E=allDim D:=by unfold allDim;simp_rw [hn]
  simp only [adjustedVertex,H,finiteVertex,vertexAmplitude,change_face_rays γ D E a b hn hξ hη,
    prod_mul_distrib,integral_const_mul]
  ring

#print axioms vertex_gauge_phase
end
end LQG.SpinFoam.Magnetic
