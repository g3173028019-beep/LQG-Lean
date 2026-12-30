import LQG.Canonical.ThiemannDouble

/-! # Local lapse and the boundary correction to the nested bracket
With position-dependent lapse N the integrated spin boundary is not zero:
∫N div J=−∫(grad N)·J up to the total outer boundary. We compute both terms
and show why a smooth unit plateau on the tangent support removes the extra
one. This makes no global finite-volume assumption on an unsmeared background.
-/
namespace LQG.Canonical
open MeasureTheory Matrix Filter
open scoped Topology
noncomputable section

def lapseCurrent (N : ScalarField) (J : Shift) : Shift := fun a y=>N y*J a y
def slopeCurrent (N : ScalarField) (J : Shift) : ScalarField := fun y=>∑ a, scalarD N y a*J a y
def axisDifferentiable (N : ScalarField) : Prop :=
  ∀ y a,DifferentiableAt ℝ (fun t=>N (coordLine y a t)) 0

theorem divergence_lapseCurrent (N : ScalarField) (J : Shift) (hn : axisDifferentiable N)
    (hj : ∀ a,axisDifferentiable (J a)) (x : V3) :
    divCurrent (lapseCurrent N J) x=N x*divCurrent J x+slopeCurrent N J x := by
  have hh (a : Coord) : scalarD (lapseCurrent N J a) x a =
      N x*scalarD (J a) x a+scalarD N x a*J a x := by
    have hd := ((hn x a).hasDerivAt.fun_mul (hj a x a).hasDerivAt).deriv
    simpa only [scalarD,lapseCurrent,coordLine_zero,add_comm] using hd
  simp only [divCurrent,slopeCurrent,hh,Finset.sum_add_distrib,Finset.mul_sum]

/-- When the coframe tangent vanishes or the lapse is locally constant to first
order, no slope term is left. This covers compactly supported tests inside
a unit-lapse plateau while N decays outside it. -/
theorem slopeCurrent_plateau (e v : Form1) (N : ScalarField) (x : V3)
    (hp : (∀ i,v i x=0) ∨ (∀ a,scalarD N x a=0)) :
    slopeCurrent N (spinBC e v) x=0 := by
  rcases hp with hp|hn
  · have hz (i j : Coord) : boundaryCurrent e v i j x=0 := by simp [boundaryCurrent,hp]
    simp [slopeCurrent,spinBC,Fin.sum_univ_three,hz]
  · simp [slopeCurrent,hn]

/-- Integrated quadratic polynomial sufficient for any lapse; the slope and outer
boundary terms are separated, so no invalid local integration by parts is needed. -/
theorem weighted_generator_rate (μ : Measure V3) [Measure.IsAddHaarMeasure μ]
    (N : ScalarField) (A e v : Form1) (γ : ℝ) (hγ : γ≠0)
    (hn : ∀ x,fiberDet (fun i=>e i x)≠0) (he : ∀ x,ChartRegular e x)
    (hv : ∀ x,ChartRegular v x) (hnear : ∀ᶠ t in 𝓝 (0:ℝ), ∀ y,fiberDet (fun i=>connection e v t i y)≠0)
    (hN : axisDifferentiable N) (hj : ∀ a,axisDifferentiable (spinBC e v a))
    (hJ : DecayingCurrent μ (lapseCurrent N (spinBC e v)))
    (h₀ : Integrable (fun y=>N y*generatorDensity A e γ y) μ)
    (hU : Integrable (fun y=>N y*fiberPair (fun i=>fixedK A e γ i y)
            (cofVar (fun i=>e i y) (fun i=>v i y))) μ)
    (hs : Integrable (slopeCurrent N (spinBC e v)) μ)
    (h₂ : Integrable (fun y=>N y*generatorPolynomial A v γ y) μ) :
    HasDerivAt (fun t=>∫ y,N y*generatorDensity A (connection e v t) γ y ∂μ)
      ((∫ y,N y*fiberPair (fun i=>fixedK A e γ i y)
        (cofVar (fun i=>e i y) (fun i=>v i y)) ∂μ) +
        (∫ y,slopeCurrent N (spinBC e v) y ∂μ)/(2*γ)) 0 := by
  let f₀ := fun y=>N y*generatorDensity A e γ y
  let f₁ := fun y=>N y*generatorLinear A e v γ y
  let f₂ := fun y=>N y*generatorPolynomial A v γ y
  let fU := fun y=>N y*fiberPair (fun i=>fixedK A e γ i y) (cofVar (fun i=>e i y) (fun i=>v i y))
  let J := spinBC e v
  let fS := slopeCurrent N J
  let fB := divCurrent (lapseCurrent N J)
  have eq (y : V3) : f₁ y=(fU y + fS y/(2*γ)) - fB y/(2*γ) := by
    dsimp only [f₁,fU,fS,fB,J]
    rw [coefficient_fixedA A e v γ hγ y (he y) (hv y) (hn y),spinBC_div,divergence_lapseCurrent N _ hN hj]
    ring
  have hb : Integrable fB μ := divCurrent_integrable hJ
  have hs' : Integrable (fun x=>fS x/(2*γ)) μ := hs.div_const _
  have hub : Integrable (fun x=>fU x+fS x/(2*γ)) μ := hU.add hs'
  have h₁ : Integrable f₁ μ := by
    rw [show f₁=fun x=>(fU x+fS x/(2*γ))-fB x/(2*γ) from funext eq]
    exact hub.sub (hb.div_const _)
  have iB : (∫ x,fB x ∂μ)=0 := integral_divCurrent_zero μ _ hJ
  have i₁ : (∫ x,f₁ x ∂μ)=(∫ x,fU x ∂μ)+(∫ x,fS x ∂μ)/(2*γ) := by
    simp_rw [eq]
    rw [integral_sub hub (hb.div_const _),integral_add hU hs',integral_div,integral_div,iB,zero_div,sub_zero]
  have pol : (fun t=>∫ y,N y*generatorDensity A (connection e v t) γ y ∂μ) =ᶠ[𝓝 (0:ℝ)]
      (fun t=>(∫ y,f₀ y ∂μ)+t*(∫ y,f₁ y ∂μ)+t^2*(∫ y,f₂ y ∂μ)) := by
    filter_upwards [hnear] with t ht
    have h (y : V3) : N y*generatorDensity A (connection e v t) γ y =
        f₀ y+t*f₁ y+t^2*f₂ y := by
      rw [generator_eq_polynomial _ _ _ _ (ht y),generator_path_polynomial A e v γ y (he y) (hv y),
        ← generator_eq_polynomial A e γ y (hn y)]
      dsimp only [f₀,f₁,f₂]; ring
    simp_rw [h]
    have ha : Integrable (fun y=>t*f₁ y) μ := h₁.const_mul t
    have hb : Integrable (fun y=>t^2*f₂ y) μ := h₂.const_mul _
    have h0 : Integrable f₀ μ := h₀
    have h01 : Integrable (fun y=>f₀ y+t*f₁ y) μ := h0.add ha
    rw [integral_add h01 hb,integral_add h0 ha,integral_const_mul,integral_const_mul]
  have hd := (((hasDerivAt_const (0:ℝ) (∫ x,f₀ x ∂μ)).fun_add
    ((hasDerivAt_id' (0:ℝ)).mul_const (∫ x,f₁ x ∂μ))).fun_add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const (∫ x,f₂ x ∂μ)))
  have hp : HasDerivAt (fun t=>∫ y,N y*generatorDensity A (connection e v t) γ y ∂μ)
      (∫ y,f₁ y ∂μ) 0 := by
    apply HasDerivAt.congr_of_eventuallyEq _ pol
    simpa using hd
  rwa [i₁] at hp

#print axioms weighted_generator_rate
end
end LQG.Canonical
