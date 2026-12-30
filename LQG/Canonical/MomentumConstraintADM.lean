import LQG.Canonical.MomentumRegular

/-! The pointwise Barbero vector constraint and the ADM momentum constraint
use different index positions and differ by γ. Identifying their individual
components without the metric would be incorrect in non-Cartesian frames. -/
namespace LQG.Canonical
open Matrix
noncomputable section

private theorem extG_zero (e K : FiberForm) (h : ∀ a b,K a ⬝ᵥ e b=K b ⬝ᵥ e a) :
    extrinsicGauss K (fiberFlux e)=0 := by
  rw [extrinsicGauss_skew]
  apply Finset.sum_eq_zero
  intro a _
  have hz : skewComponents e K a=0 := by
    fin_cases a <;> simp [skewComponents,h 2 1,h 0 2,h 1 0]
  rw [hz,zero_smul]

theorem barbero_vector_metric_ADM (Γ e K : Form1) (x : V3) (γ : ℝ)
    (he : ∀ i,CTwo (e i)) (hΓ : ChartRegular Γ x) (hK : ∀ i,componentDiff (K i) x)
    (hd : ∀ y,0<fiberDet (fun i=>e i y))
    (hT : ∀ y a b,covCurl Γ e y a b=0)
    (hS : ∀ y a b,K a y ⬝ᵥ e b y=K b y ⬝ᵥ e a y) (b : Coord) :
    vectorComponent (fun i=>triadFlux e i x) (curvature (connection Γ K γ) x) b =
     -γ * ∑ k,triadMetric e x k b *
         Vendor.Lightlike.Canonical.momentumDivergence (triadMetric e) (pullMomentum e K) k x := by
  have he' : ∀ i,componentDiff (e i) x := fun i j=>(he i j).differentiable (by norm_num) x
  have hE : ChartRegular e x := fun i j k=>(he' j k).lineDifferentiableAt (v:=Pi.single i 1)
  have hKr : ChartRegular K x := fun i j k=>(hK j k).lineDifferentiableAt (v:=Pi.single i 1)
  have hv:=vector_codazzi_off_gauss Γ e K x γ hΓ hKr he hT b
  dsimp only at hv
  rw [extG_zero _ _ (hS x),dotProduct_zero,mul_zero,add_zero] at hv
  change _ = γ*vectorComponent (fun a=>triadFlux e a x) (covCurl Γ K x) b at hv
  refine hv.trans ?_
  rw [codazzi_is_momentum_divergence Γ e K x hE hKr (hd x).ne' (hT x) b,
    mixedDiv_upstream Γ e K x b he hd (actual_momentum_regular e K x he' hK hd) (hT x) hS]
  ring

theorem barbero_momentum_constraint_iff (Γ e K : Form1) (x : V3) (γ : ℝ) (hg : γ≠0)
    (he : ∀ i,CTwo (e i)) (hΓ : ChartRegular Γ x) (hK : ∀ i,componentDiff (K i) x)
    (hd : ∀ y,0<fiberDet (fun i=>e i y)) (hT : ∀ y a b,covCurl Γ e y a b=0)
    (hS : ∀ y a b,K a y ⬝ᵥ e b y=K b y ⬝ᵥ e a y) :
    (∀ b,vectorComponent (fun i=>triadFlux e i x) (curvature (connection Γ K γ) x) b=0) ↔
    (∀ k,Vendor.Lightlike.Canonical.momentumDivergence (triadMetric e) (pullMomentum e K) k x=0) := by
  let q:=triadMetric e x
  let v:V3:=fun k=>Vendor.Lightlike.Canonical.momentumDivergence (triadMetric e) (pullMomentum e K) k x
  have hu : IsUnit q.det := by change IsUnit (metricMat _).det; rw [det_metricMat]; exact (pow_ne_zero _ (hd x).ne').isUnit
  constructor
  · intro H
    have hz : q *ᵥ v=0 := by
      funext b
      have H' := H b
      rw [barbero_vector_metric_ADM Γ e K x γ he hΓ hK hd hT hS b] at H'
      have h:= (mul_eq_zero.1 H').resolve_left (neg_ne_zero.mpr hg)
      change ∑ k,triadMetric e x b k*v k=0
      simpa only [triadMetric,metricMat_apply,dotProduct_comm (e b x)] using h
    have iz:=congrArg (fun w : V3=>q⁻¹ *ᵥ w) hz
    simp only [mulVec_mulVec,nonsing_inv_mul _ hu,one_mulVec,mulVec_zero] at iz
    exact fun k=>congrFun iz k
  · intro H k; rw [barbero_vector_metric_ADM Γ e K x γ he hΓ hK hd hT hS k]; simp [H]

#print axioms barbero_vector_metric_ADM
#print axioms barbero_momentum_constraint_iff
end
end LQG.Canonical
