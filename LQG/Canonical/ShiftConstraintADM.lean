import LQG.Canonical.HolstShift
import LQG.Canonical.MomentumConstraintADM

/-! Off-Gauss the derivative of the four-dimensional action with respect
to shift is not simply minus the restricted real-connection vector:
their difference is proportional to the rotational Gauss equation. -/
namespace LQG.Canonical.Cartan4
open Matrix
noncomputable section

theorem barbero_shift_shape (Γ K : Form1) (x : V3) (γ : ℝ) (hg : γ≠0)
    (hΓ : ChartRegular Γ x) (hK : ChartRegular K x) (a b : Coord) :
    shiftShape γ⁻¹ Γ K x a b=γ⁻¹ • curvature (connection Γ K γ) x a b-
      (γ+γ⁻¹) • (K a x ⨯₃ K b x) := by
  rw [barbero_curvature Γ K x γ hΓ hK]
  funext i; simp only [shiftShape,shapeF,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul]
  field_simp; ring

theorem off_shell_shift (Γ K : Form1) (x : V3) (E : FiberForm) (γ : ℝ) (hg : γ≠0)
    (hΓ : ChartRegular Γ x) (hK : ChartRegular K x) (b : Coord) :
    -vectorComponent E (shiftShape γ⁻¹ Γ K x) b+γ⁻¹*vectorComponent E (curvature (connection Γ K γ) x) b=
      (γ+γ⁻¹)*(K b x ⬝ᵥ extrinsicGauss (fun a=>K a x) E) := by
  rw [←quadratic_vector_gauss (fun a=>K a x) E b]
  simp only [vectorComponent,barbero_shift_shape Γ K x γ hg hΓ hK,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,Finset.sum_sub_distrib,←Finset.mul_sum]; ring

theorem symmetric_K_gauss (p k : FiberForm) (hs : ∀ a b,k a ⬝ᵥ p b=k b ⬝ᵥ p a) :
    extrinsicGauss k (fiberFlux p)=0 := by
  rw [extrinsicGauss_skew]; apply Finset.sum_eq_zero; intro j _
  have h : skewComponents p k j=0 := by
    fin_cases j <;> simp [skewComponents,hs 2 1,hs 0 2,hs 1 0]
  rw [h,zero_smul]

theorem shift_to_metric_ADM (W : Conn) (t : ℝ) (x : V3) (u : V) (e : Form1) (γ : ℝ) (b : Coord) (hg : γ≠0)
    (hw : ∀ i,DifferentiableAt ℝ (W i) (slice t x)) (hs : MetricConnectionAt W (slice t x))
    (he : ∀ i,CTwo (e i)) (hd : ∀ y,0<fiberDet (fun i=>e i y))
    (hT : ∀ y a b,covCurl (intrinsicSlice W t) e y a b=0)
    (hS : ∀ y a b,extrinsicSlice W t a y ⬝ᵥ e b y=extrinsicSlice W t b y ⬝ᵥ e a y) :
    HasDerivAt (fun s : ℝ=>actionValue γ⁻¹ (timeGauge (u+s • spatialLeg (e b x)) (fun a=>e a x)) W (slice t x))
      (∑ i,triadMetric e x i b*Vendor.Lightlike.Canonical.momentumDivergence
        (triadMetric e) (pullMomentum e (extrinsicSlice W t)) i x) 0 := by
  let Γ:=intrinsicSlice W t
  let K:=extrinsicSlice W t
  let p:=fun a=>e a x
  have gr : ChartRegular Γ x:=slice_regular spinCLM W t x hw
  have kr : ChartRegular K x:=slice_regular boostCLM W t x hw
  have kd : ∀ i,componentDiff (K i) x := fun i=>differentiableAt_pi.mp (full_slice_diff boostCLM W t x i hw)
  have off:=off_shell_shift Γ K x (fiberFlux p) γ hg gr kr b
  rw [symmetric_K_gauss p _ (hS x),dotProduct_zero,mul_zero] at off
  have m:=barbero_vector_metric_ADM Γ e K x γ he gr kd hd hT hS b
  change vectorComponent (fiberFlux p) (curvature (connection Γ K γ) x) b= _ at m
  rw [m] at off
  apply (shift_jet W t x u p γ⁻¹ b hw hs).congr_deriv
  change -vectorComponent (fiberFlux p) (shiftShape γ⁻¹ Γ K x) b=_
  field_simp at off; field_simp; nlinarith

#print axioms off_shell_shift
#print axioms shift_to_metric_ADM
end
end LQG.Canonical.Cartan4
