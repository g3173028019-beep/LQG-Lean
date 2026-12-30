import LQG.Canonical.SymplecticBoundary
import LQG.Canonical.VolumeBracket

/-! # Removing γ from the classical scalar density on the Gauss sector
We check why the term γ ε E E DΓK disappears: it is *not* valid to delete it for
arbitrary K jets at a point. For a symmetric K tensor field in a neighborhood (we
use the stronger global chart hypothesis), eᵢ∧Kⁱ vanishes identically, so its
exterior derivative vanishes; Cartan torsion zero removes the other term. The
remaining contraction is the ADM trace difference, with the curvature sign explicit.
-/
namespace LQG.Canonical
open Matrix
noncomputable section

abbrev FiberTwo := Coord → Coord → V3

def cyclicPair (e : FiberForm) (T : FiberTwo) : ℝ :=
  e 0 ⬝ᵥ T 1 2 + e 1 ⬝ᵥ T 2 0 + e 2 ⬝ᵥ T 0 1

def triadContract (E : FiberForm) (T : FiberTwo) : ℝ :=
  ∑ a, ∑ b, (E a ⨯₃ E b) ⬝ᵥ T a b

theorem triadContract_cyclic (E : FiberForm) (T : FiberTwo) (h : ∀ a b, T a b = -T b a) :
    triadContract E T = 2 * cyclicPair (fiberFlux E) T := by
  have rev (a b : Coord) : (E b ⨯₃ E a) ⬝ᵥ T b a = (E a ⨯₃ E b) ⬝ᵥ T a b := by
    rw [← cross_anticomm (E a) (E b), h b a, neg_dotProduct, dotProduct_neg, neg_neg]
  simp only [triadContract, Fin.sum_univ_three, cross_self, zero_dotProduct, add_zero, zero_add,
    cyclicPair, fiberFlux, cons_val]
  rw [rev 0 1, rev 2 0, rev 1 2]
  ring

theorem triadContract_coframe (e : FiberForm) (T : FiberTwo) (h : ∀ a b, T a b = -T b a) :
    triadContract (fiberFlux e) T = 2*fiberDet e*cyclicPair e T := by
  rw [triadContract_cyclic _ _ h]
  simp only [cyclicPair, cofactor_twice, smul_dotProduct, smul_eq_mul]
  ring

/-- A symmetric K field kills the ordinary 2-form eᵢ∧Kⁱ and its actual derivative.
Symmetry at just one point would not suffice. -/
theorem curlK_cyclic_zero (Γ e K : Form1) (x : V3) (he : ChartRegular e x)
    (hK : ChartRegular K x) (hT : ∀ a b, covCurl Γ e x a b = 0)
    (hS : ∀ y a b, K a y ⬝ᵥ e b y = K b y ⬝ᵥ e a y) :
    cyclicPair (fun a => e a x) (covCurl Γ K x) = 0 := by
  have zero (a b : Coord) (y : V3) : boundaryCurrent e K a b y = 0 := by
    rw [boundaryCurrent, dotProduct_comm (e a y) (K b y), dotProduct_comm (e b y) (K a y),
      hS y b a, sub_self]
  have derivZero (a b c : Coord) : currentD e K x a b c = 0 := by simp [currentD, zero]
  have d (a b c : Coord) : currentD e K x a b c =
      ((covDerivative Γ (e b) x a ⬝ᵥ K c x) + (e b x ⬝ᵥ covDerivative Γ (K c) x a)) -
      ((covDerivative Γ (e c) x a ⬝ᵥ K b x) + (e c x ⬝ᵥ covDerivative Γ (K b) x a)) :=
    ((hasDerivAlong_dot Γ (e b) (K c) x a (he a b) (hK a c)).fun_sub
     (hasDerivAlong_dot Γ (e c) (K b) x a (he a c) (hK a b))).deriv
  have sym (a b : Coord) : covDerivative Γ (e b) x a = covDerivative Γ (e a) x b :=
    sub_eq_zero.mp (hT a b)
  have h₀ := (d 0 1 2).symm.trans (derivZero 0 1 2)
  have h₁ := (d 1 2 0).symm.trans (derivZero 1 2 0)
  have h₂ := (d 2 0 1).symm.trans (derivZero 2 0 1)
  rw [sym 0 1,sym 0 2] at h₀
  rw [sym 1 2] at h₁
  simp only [cyclicPair, covCurl, dotProduct_sub]
  linarith

theorem curlK_contraction_zero (Γ e K : Form1) (x : V3) (he : ChartRegular e x)
    (hK : ChartRegular K x) (hT : ∀ a b, covCurl Γ e x a b = 0)
    (hS : ∀ y a b, K a y ⬝ᵥ e b y = K b y ⬝ᵥ e a y) :
    triadContract (fiberFlux (fun a => e a x)) (covCurl Γ K x) = 0 := by
  rw [triadContract_coframe _ _ (by intro a b; simp only [covCurl]; abel),
    curlK_cyclic_zero Γ e K x he hK hT hS, mul_zero]

def kineticTrace (E K : FiberForm) : ℝ :=
  (∑ a, E a ⬝ᵥ K a)^2 - ∑ a, ∑ b, (E a ⬝ᵥ K b) * (E b ⬝ᵥ K a)

/-- On torsion-free and symmetric data, all γ dependence cancels from the Lorentzian
scalar numerator before dividing by the nonzero volume. The Gauss derivative term
is genuinely derived as zero. -/
theorem scalar_on_Gauss (Γ e K : Form1) (x : V3) (γ : ℝ)
    (hΓ : ChartRegular Γ x) (he : ChartRegular e x) (hK : ChartRegular K x)
    (hT : ∀ a b, covCurl Γ e x a b = 0)
    (hS : ∀ y a b, K a y ⬝ᵥ e b y = K b y ⬝ᵥ e a y) :
    scalarNumerator Γ K (fiberFlux fun a => e a x) x γ =
      triadContract (fiberFlux fun a => e a x) (curvature Γ x) -
      kineticTrace (fiberFlux fun a => e a x) (fun a => K a x) := by
  let E := fiberFlux (fun a => e a x)
  have split : scalarNumerator Γ K E x γ =
      triadContract E (curvature Γ x) + γ*triadContract E (covCurl Γ K x) -
      kineticTrace E (fun a => K a x) := by
    rw [scalarNumerator_split Γ K E x γ hΓ hK]
    simp only [triadContract, kineticTrace, Fin.sum_univ_three, dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  have h0 := curlK_contraction_zero Γ e K x he hK hT hS
  change triadContract E (covCurl Γ K x) = 0 at h0
  rw [h0, mul_zero, add_zero] at split
  exact split

/-- The Γ-independent contraction is the invariant matrix expression (tr X)²−tr(X²)
for the densitized mixed curvature Xᵃ_b=Eᵃ·K_b. -/
theorem kineticTrace_matrix (E K : FiberForm) :
    kineticTrace E K = let X : Matrix Coord Coord ℝ := Matrix.of (fun a b => E a ⬝ᵥ K b)
                       Matrix.trace X ^ 2 - Matrix.trace (X*X) := by
  simp [kineticTrace, Matrix.trace, Matrix.diag, Matrix.mul_apply]

#print axioms curlK_cyclic_zero
#print axioms scalar_on_Gauss
#print axioms kineticTrace_matrix
end
end LQG.Canonical
