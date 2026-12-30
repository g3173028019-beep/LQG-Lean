import LQG.Canonical.HolstKinetic
import LQG.Canonical.SpatialSlice
import LQG.Canonical.ScalarGaussReduction

/-! Direct lapse derivative of the four-form. The negative-lapse Hamiltonian
coefficient is obtained by varying the tetrad time leg. The contribution
from boost rotations retains its Lorentzian sign before imposing Gauss. -/
namespace LQG.Canonical.Cartan4
open Matrix
noncomputable section

def shapeF (Γ K : Form1) (x : V3) (a b : Coord) : V3 :=
  curvature Γ x a b-K a x ⨯₃ K b x

theorem shape_skew (Γ K : Form1) (x : V3) (a b : Coord) : shapeF Γ K x a b= -shapeF Γ K x b a := by
  rw [shapeF,shapeF,curvature_antisymm Γ x a b,(cross_anticomm (K b x) (K a x)).symm]; abel

theorem curl_skew (Γ K : Form1) (x : V3) (a b : Coord) : covCurl Γ K x a b= -covCurl Γ K x b a := by simp [covCurl]

theorem move_time_leg (u : V) (p : V3) (s α : ℝ) (F : Bivector) :
    coupled α (u+s • dir 0) (spatialLeg p) F =coupled α u (spatialLeg p) F+
      s*(-p ⬝ᵥ F.2+α*(p ⬝ᵥ F.1)) := by
  have b : twoLeg (u+s • dir 0) (spatialLeg p)=twoLeg u (spatialLeg p)+(s • p,0) := by
    apply Prod.ext <;> funext i <;> fin_cases i <;> norm_num [twoLeg,toSpace,spatialLeg,dir,Pi.single_apply,cross_apply,Matrix.vecHead,Matrix.vecTail] <;> ring
  rw [coupled_components,coupled_components,b]
  simp only [Prod.fst_add,Prod.snd_add,add_zero,add_dotProduct,smul_dotProduct,smul_eq_mul,neg_dotProduct]; ring

def lapseValue (α : ℝ) (p : FiberForm) (Γ K : Form1) (x : V3) :=
  α*cyclicPair p (covCurl Γ K x)-cyclicPair p (shapeF Γ K x)

theorem lapse_affine (W : Conn) (t : ℝ) (x : V3) (u : V) (p : FiberForm) (α s : ℝ)
    (hw : ∀ b,DifferentiableAt ℝ (W b) (slice t x)) (hs : MetricConnectionAt W (slice t x)) :
    actionValue α (timeGauge (u+s • dir 0) p) W (slice t x) =
      actionValue α (timeGauge u p) W (slice t x)+s*lapseValue α p (intrinsicSlice W t) (extrinsicSlice W t) x := by
  let Γ:=intrinsicSlice W t
  let K:=extrinsicSlice W t
  let y:=slice t x
  have cur (a b : Coord) : pack (curv W a.succ b.succ y)=(covCurl Γ K x a b,shapeF Γ K x a b) :=
    space_curvature W t x a b hw hs
  have c12 : pack (curv W 2 3 y)=(covCurl Γ K x 1 2,shapeF Γ K x 1 2):=cur 1 2
  have c02 : pack (curv W 1 3 y)=(covCurl Γ K x 0 2,shapeF Γ K x 0 2):=cur 0 2
  have c01 : pack (curv W 1 2 y)=(covCurl Γ K x 0 1,shapeF Γ K x 0 1):=cur 0 1
  change fourDensity α (timeGauge (u+s • dir 0) p) (fun a b=>pack (curv W a b y))=
    fourDensity α (timeGauge u p) (fun a b=>pack (curv W a b y))+s*lapseValue α p Γ K x
  simp only [fourDensity,timeGauge,cons_val,c12,c02,c01,move_time_leg,lapseValue,cyclicPair]
  rw [curl_skew Γ K x 0 2,shape_skew Γ K x 0 2]
  simp only [dotProduct_neg,neg_dotProduct]; ring

theorem lapse_jet (W : Conn) (t : ℝ) (x : V3) (u : V) (p : FiberForm) (α : ℝ)
    (hw : ∀ b,DifferentiableAt ℝ (W b) (slice t x)) (hs : MetricConnectionAt W (slice t x)) :
    HasDerivAt (fun s:ℝ=>actionValue α (timeGauge (u+s • dir 0) p) W (slice t x))
      (lapseValue α p (intrinsicSlice W t) (extrinsicSlice W t) x) 0 := by
  simp_rw [fun s=>lapse_affine W t x u p α s hw hs]
  simpa using (hasDerivAt_const (0:ℝ) (actionValue α (timeGauge u p) W (slice t x))).fun_add
    ((hasDerivAt_id (0:ℝ)).mul_const (lapseValue α p (intrinsicSlice W t) (extrinsicSlice W t) x))

#print axioms lapse_jet
end
end LQG.Canonical.Cartan4
