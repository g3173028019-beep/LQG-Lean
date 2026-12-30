import LQG.Canonical.HolstTorsion
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Ashtekar–Barbero curvature and Lorentzian scalar numerator on a coordinate chart
Real internal su(2) in oriented cross-product coordinates, [τᵢ,τⱼ] = εᵢⱼₖτₖ.
We use A=Γ+γK and the ordinary component curvature F_ab=∂a A_b−∂b A_a+[A_a,A_b].
All first derivatives here are actual directional derivatives of functions, not free
jet slots. See Barbero, https://arxiv.org/abs/gr-qc/9410014 and Holst, Eqs. (19–21),
https://arxiv.org/html/gr-qc/9511026v1 (translate the connection signs). -/
namespace LQG.Canonical
open Matrix
noncomputable section

abbrev Coord := Fin 3
abbrev Field := V3 → V3
abbrev Form1 := Coord → Field
abbrev FiberForm := Coord → V3

def coordLine (x : V3) (a : Coord) (t : ℝ) : V3 :=
  x + t • Pi.single a 1

@[simp] theorem coordLine_zero (x : V3) (a : Coord) : coordLine x a 0 = x := by
  simp [coordLine]

def dCoord (f : Field) (x : V3) (a : Coord) : V3 := fun i =>
  deriv (fun t => f (coordLine x a t) i) 0

def RegularIn (f : Field) (x : V3) (a : Coord) : Prop := ∀ i,
  DifferentiableAt ℝ (fun t => f (coordLine x a t) i) 0

def ChartRegular (A : Form1) (x : V3) : Prop := ∀ a b, RegularIn (A b) x a

def connection (Γ K : Form1) (γ : ℝ) : Form1 := fun a x => Γ a x + γ • K a x

def curvature (A : Form1) (x : V3) (a b : Coord) : V3 :=
  dCoord (A b) x a - dCoord (A a) x b + A a x ⨯₃ A b x

def covDerivative (Γ : Form1) (f : Field) (x : V3) (a : Coord) : V3 :=
  dCoord f x a + Γ a x ⨯₃ f x

def covCurl (Γ K : Form1) (x : V3) (a b : Coord) : V3 :=
  covDerivative Γ (K b) x a - covDerivative Γ (K a) x b

theorem dCoord_affine (f g : Field) (x : V3) (a : Coord) (γ : ℝ)
    (hf : RegularIn f x a) (hg : RegularIn g x a) :
    dCoord (fun y => f y + γ • g y) x a = dCoord f x a + γ • dCoord g x a := by
  funext i
  exact ((hf i).hasDerivAt.add ((hg i).hasDerivAt.const_mul γ)).deriv

theorem curvature_antisymm (A : Form1) (x : V3) (a b : Coord) :
    curvature A x a b = -curvature A x b a := by
  rw [curvature, curvature, ← cross_anticomm (A a x) (A b x)]
  abel

/-- Full nonabelian curvature, including both mixed commutators and the quadratic term. -/
theorem barbero_curvature (Γ K : Form1) (x : V3) (γ : ℝ)
    (hΓ : ChartRegular Γ x) (hK : ChartRegular K x) (a b : Coord) :
    curvature (connection Γ K γ) x a b =
      curvature Γ x a b + γ • covCurl Γ K x a b + γ^2 • (K a x ⨯₃ K b x) := by
  have d (a b : Coord) : dCoord (connection Γ K γ b) x a =
      dCoord (Γ b) x a + γ • dCoord (K b) x a :=
    dCoord_affine (Γ b) (K b) x a γ (hΓ a b) (hK a b)
  simp only [curvature, d, covCurl, covDerivative, connection,
    map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  rw [← cross_anticomm (K a x) (Γ b x)]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

/-- The tensorial Lorentzian combination which contracts a pair of densitized triads.
There is no division by a vanishing determinant here: this is the numerator. -/
def lorCurvature (Γ K : Form1) (x : V3) (γ : ℝ) (a b : Coord) : V3 :=
  curvature (connection Γ K γ) x a b - (1+γ^2) • (K a x ⨯₃ K b x)

theorem lorCurvature_split (Γ K : Form1) (x : V3) (γ : ℝ)
    (hΓ : ChartRegular Γ x) (hK : ChartRegular K x) (a b : Coord) :
    lorCurvature Γ K x γ a b =
      curvature Γ x a b + γ • covCurl Γ K x a b - K a x ⨯₃ K b x := by
  rw [lorCurvature, barbero_curvature Γ K x γ hΓ hK]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

def scalarNumerator (Γ K : Form1) (E : FiberForm) (x : V3) (γ : ℝ) : ℝ :=
  ∑ a, ∑ b, (E a ⨯₃ E b) ⬝ᵥ lorCurvature Γ K x γ a b

/-- The K² piece equals the conventional antisymmetrized ADM expression;
the equality holds for arbitrary E and is independent of a choice of coordinates in su(2).
The ∑a,b counts both orderings, as in Einstein summation. -/
theorem scalarNumerator_split (Γ K : Form1) (E : FiberForm) (x : V3) (γ : ℝ)
    (hΓ : ChartRegular Γ x) (hK : ChartRegular K x) :
    scalarNumerator Γ K E x γ =
      ∑ a, ∑ b, (((E a ⨯₃ E b) ⬝ᵥ (curvature Γ x a b + γ • covCurl Γ K x a b))
        - ((E a ⬝ᵥ K a x) * (E b ⬝ᵥ K b x) - (E a ⬝ᵥ K b x) * (E b ⬝ᵥ K a x))) := by
  simp only [scalarNumerator, lorCurvature_split Γ K x γ hΓ hK, dotProduct_sub, cross_dot_cross]

#print axioms barbero_curvature
#print axioms scalarNumerator_split
end
end LQG.Canonical
