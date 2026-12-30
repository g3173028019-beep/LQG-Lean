import LQG.Canonical.LapseCurrent

/-! # Local version of the twice-iterated classical master identity
On an infinite-volume chart, introduce a compact or otherwise integrable local
lapse into H_E. The variation of its resulting integrated K generator acquires
a calculable ∂N correction, which vanishes on a plateau containing the test.
Conditioning the variation this way does not require ∫√q over the whole chart.
-/
namespace LQG.Canonical
open MeasureTheory Matrix Filter
open scoped Topology
noncomputable section

def localInner (μ : Measure V3) (κ γ : ℝ) (N : ScalarField) (A e : Form1) :=
  deriv (fun s => smearedEuclid μ κ N e (connection A (volFlow κ γ e) s)) 0

structure LocalVolumeData (μ : Measure V3) (κ γ : ℝ) (N : ScalarField) (A e : Form1) : Prop where
  positive : ∀ y, 0 < fiberDet (fun i=>e i y)
  e_reg : ∀ y,ChartRegular e y
  gamma_reg : ∀ y,ChartRegular (canonicalGamma e) y
  k_reg : ∀ y,ChartRegular (fixedK A e γ) y
  h_int : Integrable (fun y=>N y*euclidDensity κ e A y) μ
  tr_int : Integrable (fun y=>N y*generatorDensity A e γ y) μ
  q_int : Integrable (fun y=>N y*quadEuclid κ e e y) μ

theorem localInner_eq (μ : Measure V3) (κ γ : ℝ) (N : ScalarField) (A e : Form1)
    (hκ : κ≠0) (hγ : γ≠0) (d : LocalVolumeData μ κ γ N A e) :
    localInner μ κ γ N A e=γ^2*(∫ y,N y*generatorDensity A e γ y ∂μ) := by
  have h := smeared_Hamiltonian_volume μ κ γ N (canonicalGamma e) e (fixedK A e γ)
    hκ d.positive (fun y=>canonicalGamma_torsion e y (d.positive y).ne') d.e_reg d.gamma_reg d.k_reg
    (by simpa only [reconstruct_A A e γ hγ] using d.h_int) d.tr_int d.q_int
  simpa only [localInner,traceK,generatorDensity,reconstruct_A A e γ hγ] using h.deriv

theorem local_double_bracket (μ : Measure V3) [Measure.IsAddHaarMeasure μ] (κ γ : ℝ)
    (N : ScalarField) (A e U : Form1) (hκ : κ≠0) (hγ : γ≠0)
    (hd : LocalVolumeData μ κ γ N A e) (hv : ∀ y,ChartRegular (liftField e U) y)
    (hnear : ∀ᶠ t in 𝓝 (0:ℝ), LocalVolumeData μ κ γ N A (connection e (liftField e U) t))
    (hN : axisDifferentiable N) (hj : ∀ a,axisDifferentiable (spinBC e (liftField e U) a))
    (hJ : DecayingCurrent μ (lapseCurrent N (spinBC e (liftField e U))))
    (hU : Integrable (fun y=>N y*fiberPair (fun i=>fixedK A e γ i y) (fun i=>U i y)) μ)
    (hs : Integrable (slopeCurrent N (spinBC e (liftField e U))) μ)
    (h₂ : Integrable (fun y=>N y*generatorPolynomial A (liftField e U) γ y) μ) :
    κ*γ*deriv (fun t=>localInner μ κ γ N A (connection e (liftField e U) t)) 0 =
      κ*γ^3*((∫ y,N y*fiberPair (fun i=>fixedK A e γ i y) (fun i=>U i y) ∂μ) +
        (∫ y,slopeCurrent N (spinBC e (liftField e U)) y ∂μ)/(2*γ)) := by
  let v:=liftField e U
  have lift (y : V3) : cofVar (fun i=>e i y) (fun i=>v i y) = (fun i=>U i y) :=
    cof_flux_lift _ _ (hd.positive y).ne'
  have hg := weighted_generator_rate μ N A e v γ hγ (fun y=>(hd.positive y).ne') hd.e_reg hv
    (hnear.mono (fun _ d y=>(d.positive y).ne')) hN hj hJ hd.tr_int (by simpa only [lift] using hU) hs h₂
  simp only [lift] at hg
  have eq : (fun t=>localInner μ κ γ N A (connection e v t)) =ᶠ[𝓝 (0:ℝ)]
    (fun t=>γ^2*(∫ y,N y*generatorDensity A (connection e v t) γ y ∂μ)) :=
    hnear.mono (fun t d=>localInner_eq μ κ γ N A (connection e v t) hκ hγ d)
  rw [((hg.const_mul (γ^2)).congr_of_eventuallyEq eq).deriv]; ring

/-- Applies directly to compactly supported tests on the region of a constant
lapse: the lost boundary term is zero by an explicit product, not by decree. -/
theorem local_double_plateau (μ : Measure V3) [Measure.IsAddHaarMeasure μ] (κ γ : ℝ)
    (N : ScalarField) (A e U : Form1) (hκ : κ≠0) (hγ : γ≠0)
    (hd : LocalVolumeData μ κ γ N A e) (hv : ∀ y,ChartRegular (liftField e U) y)
    (hnear : ∀ᶠ t in 𝓝 (0:ℝ), LocalVolumeData μ κ γ N A (connection e (liftField e U) t))
    (hN : axisDifferentiable N) (hj : ∀ a,axisDifferentiable (spinBC e (liftField e U) a))
    (hJ : DecayingCurrent μ (lapseCurrent N (spinBC e (liftField e U))))
    (hU : Integrable (fun y=>N y*fiberPair (fun i=>fixedK A e γ i y) (fun i=>U i y)) μ)
    (h₂ : Integrable (fun y=>N y*generatorPolynomial A (liftField e U) γ y) μ)
    (hplateau : ∀ y,(∀ i,liftField e U i y=0) ∨ (∀ a,scalarD N y a=0)) :
    κ*γ*deriv (fun t=>localInner μ κ γ N A (connection e (liftField e U) t)) 0 =
      κ*γ^3*(∫ y,N y*fiberPair (fun i=>fixedK A e γ i y) (fun i=>U i y) ∂μ) := by
  have hzero : slopeCurrent N (spinBC e (liftField e U))=(fun _=>0) :=
    funext fun y=>slopeCurrent_plateau e (liftField e U) N y (hplateau y)
  have hs : Integrable (slopeCurrent N (spinBC e (liftField e U))) μ := by rw [hzero]; exact integrable_zero V3 ℝ μ
  rw [local_double_bracket μ κ γ N A e U hκ hγ hd hv hnear hN hj hJ hU hs h₂,hzero]
  simp

#print axioms local_double_bracket
#print axioms local_double_plateau
end
end LQG.Canonical
