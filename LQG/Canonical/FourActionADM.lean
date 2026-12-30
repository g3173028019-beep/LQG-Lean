import LQG.Canonical.HolstLapse
import LQG.Canonical.ADMSmoothData

/-! From the actual four-dimensional Lorentz curvature to the separately
defined metric-only ADM Hamiltonian. Off shell the comparison displays the
e∧DΓK correction; it vanishes by *differentiated* triad compatibility and
extrinsic-curvature symmetry, not by demanding equality of the two scalars. -/
namespace LQG.Canonical.Cartan4
open Matrix
noncomputable section

theorem scalar_cyclic (Γ K : Form1) (x : V3) (p : FiberForm) (γ : ℝ)
    (hΓ : ChartRegular Γ x) (hK : ChartRegular K x) :
    scalarNumerator Γ K (fiberFlux p) x γ =
    2*fiberDet p*(cyclicPair p (shapeF Γ K x)+γ*cyclicPair p (covCurl Γ K x)) := by
  let F := fun a b=>shapeF Γ K x a b+γ • covCurl Γ K x a b
  have eq (a b : Coord) : lorCurvature Γ K x γ a b=F a b := by
    rw [lorCurvature_split Γ K x γ hΓ hK]; dsimp [F,shapeF]; abel
  have sk (a b : Coord) : F a b= -F b a := by
    dsimp [F]; rw [shape_skew Γ K x a b,curl_skew Γ K x a b,smul_neg,neg_add]
  change triadContract (fiberFlux p) (lorCurvature Γ K x γ) = _
  rw [show lorCurvature Γ K x γ=F from funext (fun a=>funext (eq a)),triadContract_coframe p F sk]
  simp only [F,cyclicPair,dotProduct_add,dotProduct_smul,smul_eq_mul]; ring

theorem off_shell_lapse (α γ : ℝ) (Γ K : Form1) (x : V3) (p : FiberForm)
    (hp : 0<fiberDet p) (hΓ : ChartRegular Γ x) (hK : ChartRegular K x) :
    2*lapseValue α p Γ K x+scalarNumerator Γ K (fiberFlux p) x γ / fiberVolume (fiberFlux p)=
    2*(α+γ)*cyclicPair p (covCurl Γ K x) := by
  rw [scalar_cyclic Γ K x p γ hΓ hK,volume_cofactor,abs_of_pos hp,lapseValue]
  field_simp; ring

theorem lapse_to_metric_ADM (W : Conn) (t : ℝ) (x : V3) (u : V) (e : Form1) (α γ : ℝ)
    (hw : ∀ b,DifferentiableAt ℝ (W b) (slice t x)) (hs : MetricConnectionAt W (slice t x))
    (he : ∀ i,CTwo (e i)) (hd : ∀ y,0<fiberDet (fun i=>e i y))
    (hT : ∀ y a b,covCurl (intrinsicSlice W t) e y a b=0)
    (hS : ∀ y a b,extrinsicSlice W t a y ⬝ᵥ e b y = extrinsicSlice W t b y ⬝ᵥ e a y) :
    HasDerivAt (fun s:ℝ=>actionValue α (timeGauge (u+s • dir 0) (fun a=>e a x)) W (slice t x))
       (-(Vendor.Lightlike.Canonical.hamiltonianDensity (triadMetric e) (pullMomentum e (extrinsicSlice W t)) x)/2) 0 := by
  let Γ:=intrinsicSlice W t
  let K:=extrinsicSlice W t
  let p:=fun a=>e a x
  have hGr : ChartRegular Γ x := slice_regular spinCLM W t x hw
  have hKr : ChartRegular K x := slice_regular boostCLM W t x hw
  have hEr : ChartRegular e x := fun i j=>ctwo_regular _ (he j) x i
  have off:=off_shell_lapse α γ Γ K x p (hd x) hGr hKr
  have dz:=curlK_cyclic_zero Γ e K x hEr hKr (hT x) hS
  change cyclicPair p (covCurl Γ K x)=0 at dz
  rw [dz,mul_zero] at off
  have hΓ : ∀ a,componentDiff (Γ a) x := fun a=>differentiableAt_pi.mp (full_slice_diff spinCLM W t x a hw)
  have ad:=holst_smooth_ADM Γ e K x γ he hΓ hKr (fun y=>(hd y).ne') hT hS
  change scalarNumerator Γ K (fiberFlux p) x γ / fiberVolume (fiberFlux p)=_ at ad
  rw [ad] at off
  apply (lapse_jet W t x u p α hw hs).congr_deriv
  change lapseValue α p Γ K x = -(Vendor.Lightlike.Canonical.hamiltonianDensity (triadMetric e) (pullMomentum e K) x)/2
  linarith

#print axioms off_shell_lapse
#print axioms lapse_to_metric_ADM
end
end LQG.Canonical.Cartan4
