import LQG.Canonical.CartanDiffeo

/-! # The classical Gauss moment map and its exact first-class variation
Unscaled G[α] = ∫α·DₐEᵃ. The true common physical factor 1/(κγ) multiplies G and
the phase-space two-form, and cancels when finding its vector field.
The proof computes actual directional derivatives in both (A,E); it includes the
derivative of the local smearing and keeps the total-divergence surface charge. -/
namespace LQG.Canonical
open Matrix
noncomputable section

def gaussLin (A E B U : Form1) (x : V3) : V3 :=
  ∑ a, (covDerivative A (U a) x a + B a x ⨯₃ E a x)

def gaugeA (A : Form1) (α : Field) : Form1 := fun a x => -covDerivative A α x a
def gaugeE (E : Form1) (α : Field) : Form1 := fun a x => α x ⨯₃ E a x

def cotangentTwoForm (P Q B U : FiberForm) : ℝ :=
  ∑ a, (P a ⬝ᵥ U a - B a ⬝ᵥ Q a)

theorem gauss_affine (A E B U : Form1) (x : V3) (t : ℝ) (hE : ChartRegular E x)
    (hU : ChartRegular U x) :
    gauss (connection A B t) (connection E U t) x =
    gauss A E x + t • gaussLin A E B U x + t^2 • extrinsicGauss (fun a => B a x) (fun a => U a x) := by
  have d (a : Coord) : dCoord (connection E U t a) x a =
      dCoord (E a) x a + t • dCoord (U a) x a :=
    dCoord_affine (E a) (U a) x a t (hE a a) (hU a a)
  simp only [gauss, gaussLin, extrinsicGauss, covDerivative, d, connection, Fin.sum_univ_three,
    map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  funext i
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- Genuine derivative (not formal bookkeeping) of the Gauss charge density along
arbitrary straight perturbations at every chart point satisfying the stated regularity. -/
theorem gauss_hasVariation (A E B U : Form1) (x : V3) (i : Coord) (hE : ChartRegular E x)
    (hU : ChartRegular U x) :
    HasDerivAt (fun t => gauss (connection A B t) (connection E U t) x i)
      (gaussLin A E B U x i) 0 := by
  simp_rw [gauss_affine A E B U x _ hE hU]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  convert (((hasDerivAt_const (0:ℝ) (gauss A E x i)).fun_add
    ((hasDerivAt_id' (0:ℝ)).mul_const (gaussLin A E B U x i))).fun_add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const (extrinsicGauss (fun a => B a x) (fun a => U a x) i))) using 1 <;> norm_num

/-- Local IBP for the Hamiltonian variation. Integrating it on a chart with a boundary
leaves the displayed boundary flux. -/
theorem gauss_moment_density (A E B U : Form1) (α : Field) (x : V3)
    (hα : ∀ a, RegularIn α x a) (hU : ChartRegular U x) :
    α x ⬝ᵥ gaussLin A E B U x =
      cotangentTwoForm (fun a => gaugeA A α a x) (fun a => gaugeE E α a x)
        (fun a => B a x) (fun a => U a x) +
        ∑ a, deriv (fun t => α (coordLine x a t) ⬝ᵥ U a (coordLine x a t)) 0 := by
  have d (a : Coord) := (hasDerivAlong_dot A α (U a) x a (hα a) (hU a a)).deriv
  have cyc (a : Coord) : α x ⬝ᵥ B a x ⨯₃ E a x = -(B a x ⬝ᵥ α x ⨯₃ E a x) := by
    rw [triple_product_permutation (α x) (B a x) (E a x), ← cross_anticomm (α x) (E a x), dotProduct_neg]
  simp only [gaussLin, cotangentTwoForm, gaugeA, gaugeE, d, Fin.sum_univ_three, dotProduct_add,
    neg_dotProduct, cyc]
  ring

/-- Exact off-shell Gauss covariance under spatially varying rotations. The ∂α terms
cancel between the actual derivative of E and the inhomogeneous gauge variation of A. -/
theorem gauss_gauge_covariant (A E : Form1) (α : Field) (x : V3)
    (hα : ∀ a, RegularIn α x a) (hE : ChartRegular E x) :
    gaussLin A E (gaugeA A α) (gaugeE E α) x = α x ⨯₃ gauss A E x := by
  have d (a : Coord) : covDerivative A (gaugeE E α a) x a =
      covDerivative A α x a ⨯₃ E a x + α x ⨯₃ covDerivative A (E a) x a :=
    covDerivative_cross A α (E a) x a (hα a) (hE a a)
  simp only [gaussLin, d, gaugeA, gauss, map_sum, map_neg, LinearMap.neg_apply]
  apply Finset.sum_congr rfl
  intro i _
  abel

/-- α paired with the β variation of G has precisely the su(2) charge [α,β]·G,
pointwise and without imposing G=0. This is distinct from the scalar-constraint algebra. -/
theorem gauss_charge_closure (A E : Form1) (α β : Field) (x : V3)
    (hβ : ∀ a, RegularIn β x a) (hE : ChartRegular E x) :
    α x ⬝ᵥ gaussLin A E (gaugeA A β) (gaugeE E β) x = (α x ⨯₃ β x) ⬝ᵥ gauss A E x := by
  rw [gauss_gauge_covariant A E β x hβ hE, dotProduct_comm (α x ⨯₃ β x) (gauss A E x),
    triple_product_permutation (gauss A E x) (α x) (β x)]

#print axioms gauss_hasVariation
#print axioms gauss_moment_density
#print axioms gauss_charge_closure
end
end LQG.Canonical
