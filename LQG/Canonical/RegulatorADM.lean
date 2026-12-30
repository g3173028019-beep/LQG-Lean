import LQG.Canonical.LorentzianRegulator
import LQG.Canonical.ADMSmoothData

/-! Rejoin the tested Hamiltonian-with-volume generator, real edge solutions,
and the independently computed metric ADM density. For arbitrary relative
regulator scales and a positive coframe, the local smooth Lorentzian limit is
the selectively ported Lightlike ADM result (with our gravitational constant).
No convergence of the corresponding quantum constraint is being asserted. -/
namespace LQG.Canonical.Plaquette
open Matrix Filter Topology MeasureTheory
noncomputable section

theorem fixedK_is_K (Γ e K : Form1) (γ : ℝ) (hγ : γ≠0)
    (hn : ∀ x, fiberDet (fun i=>e i x)≠0) (hT : ∀ x a b, covCurl Γ e x a b=0) :
    fixedK (connection Γ K γ) e γ = K := by
  funext a x
  have d := congrFun (canonicalGamma_unique Γ e x (hn x) (hT x)) a
  simp [fixedK,connection,←d,smul_smul,hγ]

/-- This is the weak, differentiable-functional meaning of the tangent
κγ³K inserted in LorentzCell: the inner bracket is an actual derivative of
H_E in the volume Hamiltonian vector, not a definition by K. -/
theorem true_outer_tangent (μ : Measure V3) [Measure.IsAddHaarMeasure μ]
    (Γ e K U : Form1) (κ γ : ℝ) (hκ : κ≠0) (hγ : γ≠0)
    (hT : ∀ x a b, covCurl Γ e x a b=0)
    (hd : VolumeData μ κ γ (connection Γ K γ) e)
    (hv : ∀ x,ChartRegular (liftField e U) x)
    (hnear : ∀ᶠ t in 𝓝 (0:ℝ), VolumeData μ κ γ (connection Γ K γ) (connection e (liftField e U) t))
    (hJ : DecayingCurrent μ (spinBC e (liftField e U)))
    (hU : Integrable (fun x=>fiberPair (fun i=>K i x) (fun i=>U i x)) μ)
    (h₂ : Integrable (generatorPolynomial (connection Γ K γ) (liftField e U) γ) μ) :
    κ*γ*deriv (fun t=>innerEuclidVolume μ κ γ (connection Γ K γ) (connection e (liftField e U) t)) 0 =
      κ*γ^3*(∫ x,fiberPair (fun i=>K i x) (fun i=>U i x) ∂μ) := by
  have h := fixedK_is_K Γ e K γ hγ (fun x=>(hd.positive x).ne') hT
  simpa only [h] using tested_double_bracket μ κ γ (connection Γ K γ) e U hκ hγ hd hv hnear hJ
    (by simpa only [h] using hU) h₂

theorem regulator_to_metric_ADM (Γ e K : Form1) (κ γ : ℝ) (x : V3)
    (C : LorentzCell Γ e K κ γ x)
    (hd : ∀ y, 0<fiberDet (fun i=>e i y)) (hκ : κ≠0) (hγ : γ≠0)
    (he : ∀ i, CTwo (e i)) (hΓ : ∀ a, componentDiff (Γ a) x)
    (hK : ChartRegular K x) (hT : ∀ y i j, covCurl Γ e y i j=0)
    (hS : ∀ y a b, K a y ⬝ᵥ e b y = K b y ⬝ᵥ e a y)
    {T : Type*} {l : Filter T} (r : T→V3) (hr : ∀ a,Tendsto (fun z=>r z a) l (𝓝[≠] (0:ℝ))) :
    Tendsto (fun z=>fullRegulator C (r z)) l
      (𝓝 (Vendor.Lightlike.Canonical.hamiltonianDensity (triadMetric e) (pullMomentum e K) x/(2*κ))) := by
  have h:=holst_smooth_ADM Γ e K x γ he hΓ hK (fun y=>(hd y).ne') hT hS
  have hreg : ChartRegular Γ x := fun i j k=>(hΓ j k).lineDifferentiableAt (v:=Pi.single i 1)
  have d := full_regulator_limit C (hd x) (chartRegular_connection Γ K x γ hreg hK) hκ hγ r hr
  have eq : holstDensity Γ e K κ γ x =
      Vendor.Lightlike.Canonical.hamiltonianDensity (triadMetric e) (pullMomentum e K) x/(2*κ) := by
    rw [←h,holstDensity,triadAt]; ring
  rwa [eq] at d

#print axioms true_outer_tangent
#print axioms regulator_to_metric_ADM
end
end LQG.Canonical.Plaquette
