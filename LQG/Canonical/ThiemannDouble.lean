import LQG.Canonical.PolynomialGenerator

/-! # Exact classical nested Poisson identity on smeared test fields
The inner bracket is defined as the derivative of the integrated Euclidean
Hamiltonian under the actual volume Hamiltonian vector field; it is not defined
to equal trace K. The second derivative is at *fixed A* along an arbitrary
densitized-triad test direction U, lifted to actual coframes. In our conventions
{A[U],{H_E[1],V}}=κγ³∫U·K. Hypotheses display the integrability and uniform
nondegeneracy needed on this global chart. This is not a quantum commutator.
-/
namespace LQG.Canonical
open MeasureTheory Filter Matrix
open scoped Topology
noncomputable section

def integratedGenerator (μ : Measure V3) (A e : Form1) (γ : ℝ) :=
  ∫ y, generatorDensity A e γ y ∂μ

def innerEuclidVolume (μ : Measure V3) (κ γ : ℝ) (A e : Form1) :=
  deriv (fun s => smearedEuclid μ κ (fun _=>1) e (connection A (volFlow κ γ e) s)) 0

/-- All are input regularity, orientation or integrability, not bracket closure. -/
structure VolumeData (μ : Measure V3) (κ γ : ℝ) (A e : Form1) : Prop where
  positive : ∀ y, 0 < fiberDet (fun i=>e i y)
  e_reg : ∀ x, ChartRegular e x
  gamma_reg : ∀ x, ChartRegular (canonicalGamma e) x
  k_reg : ∀ x, ChartRegular (fixedK A e γ) x
  h_int : Integrable (euclidDensity κ e A) μ
  tr_int : Integrable (generatorDensity A e γ) μ
  q_int : Integrable (quadEuclid κ e e) μ

theorem reconstruct_A (A e : Form1) (γ : ℝ) (hγ : γ≠0) :
    connection (canonicalGamma e) (fixedK A e γ) γ=A := by
  funext i x
  simp [connection,fixedK,smul_smul,hγ]

theorem inner_eq_generator (μ : Measure V3) (κ γ : ℝ) (A e : Form1) (hκ : κ≠0)
    (hγ : γ≠0) (hd : VolumeData μ κ γ A e) :
    innerEuclidVolume μ κ γ A e=γ^2*integratedGenerator μ A e γ := by
  have hi : Integrable (fun y=>traceK e (fixedK A e γ) y) μ := hd.tr_int
  have h := smeared_Hamiltonian_volume μ κ γ (fun _=>1) (canonicalGamma e) e (fixedK A e γ)
    hκ hd.positive (fun y=> canonicalGamma_torsion e y (hd.positive y).ne') hd.e_reg
    hd.gamma_reg hd.k_reg (by simpa only [one_mul,reconstruct_A A e γ hγ] using hd.h_int)
    (by simpa only [one_mul] using hi)
    (by simpa only [one_mul] using hd.q_int)
  simpa only [innerEuclidVolume,integratedGenerator,traceK,generatorDensity,one_mul,
    reconstruct_A A e γ hγ] using h.deriv

theorem integrated_generator_rate (μ : Measure V3) [Measure.IsAddHaarMeasure μ]
    (A e v : Form1) (γ : ℝ) (hγ : γ≠0) (hn : ∀ x, fiberDet (fun i=>e i x)≠0)
    (he : ∀ x,ChartRegular e x) (hv : ∀ x,ChartRegular v x)
    (hnear : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, fiberDet (fun i=>connection e v t i x)≠0)
    (hJ : DecayingCurrent μ (spinBC e v))
    (h₀ : Integrable (generatorDensity A e γ) μ)
    (hU : Integrable (fun x=>fiberPair (fun i=>fixedK A e γ i x)
       (cofVar (fun i=>e i x) (fun i=>v i x))) μ)
    (h₂ : Integrable (generatorPolynomial A v γ) μ) :
    HasDerivAt (fun t=>integratedGenerator μ A (connection e v t) γ)
       (∫ x, fiberPair (fun i=>fixedK A e γ i x) (cofVar (fun i=>e i x) (fun i=>v i x)) ∂μ) 0 := by
  let f₀ := generatorDensity A e γ
  let f₁ := generatorLinear A e v γ
  let f₂ := generatorPolynomial A v γ
  let fU := fun x=>fiberPair (fun i=>fixedK A e γ i x) (cofVar (fun i=>e i x) (fun i=>v i x))
  have eq₁ (x : V3) : f₁ x=fU x-divCurrent (spinBC e v) x/(2*γ) := by
    dsimp only [f₁,fU]
    rw [coefficient_fixedA A e v γ hγ x (he x) (hv x) (hn x),spinBC_div]
  have h₁ : Integrable f₁ μ := by
    have h' : f₁=fun x=>fU x-divCurrent (spinBC e v) x/(2*γ) := funext eq₁
    rw [h']; exact hU.sub ((divCurrent_integrable hJ).div_const _)
  have I₁ : (∫ x,f₁ x ∂μ) = ∫ x,fU x ∂μ := by
    simp_rw [eq₁]
    rw [integral_sub hU ((divCurrent_integrable hJ).div_const _),integral_div,
      integral_divCurrent_zero μ _ hJ, zero_div,sub_zero]
  have pol :
      (fun t=>integratedGenerator μ A (connection e v t) γ) =ᶠ[𝓝 (0:ℝ)]
      (fun t=>(∫ x,f₀ x ∂μ)+t*(∫ x,fU x ∂μ)+t^2*(∫ x,f₂ x ∂μ)) := by
    filter_upwards [hnear] with t ht
    have h (x : V3) : generatorDensity A (connection e v t) γ x =
        (f₀ x+t*f₁ x)+t^2*f₂ x := by
      rw [generator_eq_polynomial _ _ _ _ (ht x),generator_path_polynomial A e v γ x (he x) (hv x),
        ← generator_eq_polynomial A e γ x (hn x)]
    unfold integratedGenerator
    simp_rw [h]
    have hA : Integrable (fun y=>t*f₁ y) μ := h₁.const_mul t
    have hB : Integrable (fun y=>t^2*f₂ y) μ := h₂.const_mul _
    have hf : Integrable f₀ μ := h₀
    have h01 : Integrable (fun y=>f₀ y+t*f₁ y) μ := hf.add hA
    rw [integral_add h01 hB,integral_add hf hA,integral_const_mul,integral_const_mul,I₁]
  have derivPoly := (((hasDerivAt_const (0:ℝ) (∫ x,f₀ x ∂μ)).fun_add
    ((hasDerivAt_id' (0:ℝ)).mul_const (∫ x,fU x ∂μ))).fun_add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const (∫ x,f₂ x ∂μ)))
  have hpD : HasDerivAt (fun t:ℝ=>(∫ x,f₀ x ∂μ)+t*(∫ x,fU x ∂μ)+t^2*(∫ x,f₂ x ∂μ))
      (∫ x,fU x ∂μ) 0 := by simpa using derivPoly
  exact hpD.congr_of_eventuallyEq pol

/-- Choose an actual coframe path for a requested *arbitrary* E variation U. -/
def liftField (e U : Form1) : Form1 := fun a y=>
  liftFluxVariation (fun i=>e i y) (fun i=>U i y) a

theorem tested_double_bracket (μ : Measure V3) [Measure.IsAddHaarMeasure μ] (κ γ : ℝ)
    (A e U : Form1) (hκ : κ≠0) (hγ : γ≠0) (hd : VolumeData μ κ γ A e)
    (hv : ∀ x,ChartRegular (liftField e U) x)
    (hnear : ∀ᶠ t in 𝓝 (0:ℝ), VolumeData μ κ γ A (connection e (liftField e U) t))
    (hJ : DecayingCurrent μ (spinBC e (liftField e U)))
    (hU : Integrable (fun x=>fiberPair (fun i=>fixedK A e γ i x) (fun i=>U i x)) μ)
    (h₂ : Integrable (generatorPolynomial A (liftField e U) γ) μ) :
    κ*γ*deriv (fun t=>innerEuclidVolume μ κ γ A (connection e (liftField e U) t)) 0 =
      κ*γ^3*(∫ x,fiberPair (fun i=>fixedK A e γ i x) (fun i=>U i x) ∂μ) := by
  let v := liftField e U
  have lift (x : V3) : cofVar (fun i=>e i x) (fun i=>v i x) = (fun i=>U i x) :=
    cof_flux_lift _ _ (hd.positive x).ne'
  have hg := integrated_generator_rate μ A e v γ hγ (fun y=>(hd.positive y).ne') hd.e_reg hv
    (hnear.mono (fun _ d y=>(d.positive y).ne')) hJ hd.tr_int
    (by simpa only [lift] using hU) h₂
  simp only [lift] at hg
  have eq : (fun t=>innerEuclidVolume μ κ γ A (connection e v t)) =ᶠ[𝓝 (0:ℝ)]
      (fun t=>γ^2*integratedGenerator μ A (connection e v t) γ) :=
    hnear.mono (fun t d=>inner_eq_generator μ κ γ A (connection e v t) hκ hγ d)
  rw [((hg.const_mul (γ^2)).congr_of_eventuallyEq eq).deriv]; ring

#print axioms integrated_generator_rate
#print axioms tested_double_bracket
end
end LQG.Canonical
