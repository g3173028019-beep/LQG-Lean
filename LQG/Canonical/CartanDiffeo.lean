import LQG.Canonical.SymplecticBoundary

/-! # Improved spatial diffeomorphism constraint in a real-connection chart
Writing Λ=NᵃAₐ, the two distinct generators V[N] and D[N]=V[N]−G[Λ] are often
confused. We prove i_N F + DΛ = L_N A for arbitrary spatially varying shifts, and prove
that the cotangent generator's density Eᵃ·L_N Aₐ equals D's density plus an explicit
ordinary divergence. Classically local; no appeal to infinitesimal gauge covariance
as an axiom, no implicit boundary conditions. -/
namespace LQG.Canonical
open Matrix
noncomputable section

abbrev ScalarField := V3 → ℝ
abbrev Shift := Coord → ScalarField

def scalarD (f : ScalarField) (x : V3) (a : Coord) : ℝ :=
  deriv (fun t => f (coordLine x a t)) 0

def shiftRegular (N : Shift) (x : V3) : Prop := ∀ a b,
  DifferentiableAt ℝ (fun t => N b (coordLine x a t)) 0

def shiftConnection (N : Shift) (A : Form1) : Field := fun x => ∑ b, N b x • A b x

private theorem shiftConnection_hasD (N : Shift) (A : Form1) (x : V3) (a i : Coord)
    (hN : shiftRegular N x) (hA : ChartRegular A x) :
    HasDerivAt (fun t => shiftConnection N A (coordLine x a t) i)
      (∑ b, (scalarD (N b) x a * A b x i + N b x * dCoord (A b) x a i)) 0 := by
  have hp (b : Coord) := (hN a b).hasDerivAt.fun_mul ((hA a b i).hasDerivAt)
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun b _ => hp b)
  simpa only [shiftConnection, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dCoord,
    scalarD, coordLine_zero] using hs

theorem shiftConnection_regular (N : Shift) (A : Form1) (x : V3) (a : Coord)
    (hN : shiftRegular N x) (hA : ChartRegular A x) : RegularIn (shiftConnection N A) x a :=
  fun i => (shiftConnection_hasD N A x a i hN hA).differentiableAt

theorem dCoord_shiftConnection (N : Shift) (A : Form1) (x : V3) (a : Coord)
    (hN : shiftRegular N x) (hA : ChartRegular A x) :
    dCoord (shiftConnection N A) x a = ∑ b, (scalarD (N b) x a • A b x +
      N b x • dCoord (A b) x a) := by
  funext i
  simpa only [dCoord, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    using (shiftConnection_hasD N A x a i hN hA).deriv

def lieConnection (N : Shift) (A : Form1) (x : V3) (a : Coord) : V3 :=
  ∑ b, (N b x • dCoord (A a) x b + scalarD (N b) x a • A b x)

def transportCurvature (N : Shift) (A : Form1) (x : V3) (a : Coord) : V3 :=
  ∑ b, N b x • curvature A x b a

/-- Local coordinate Cartan identity with the nonabelian connection commutator, checked
using the derivative of the inhomogeneous shift as well as that of the connection. -/
theorem lieConnection_cartan (N : Shift) (A : Form1) (x : V3) (a : Coord)
    (hN : shiftRegular N x) (hA : ChartRegular A x) :
    lieConnection N A x a = transportCurvature N A x a +
      covDerivative A (shiftConnection N A) x a := by
  simp only [lieConnection, transportCurvature, covDerivative, dCoord_shiftConnection N A x a hN hA,
    curvature, shiftConnection, Fin.sum_univ_three, map_add, map_smul]
  rw [← cross_anticomm (A 0 x) (A a x), ← cross_anticomm (A 1 x) (A a x),
    ← cross_anticomm (A 2 x) (A a x)]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

def vectorConstraint (N : Shift) (A E : Form1) (x : V3) : ℝ :=
  ∑ a, E a x ⬝ᵥ transportCurvature N A x a

def improvedConstraint (N : Shift) (A E : Form1) (x : V3) : ℝ :=
  vectorConstraint N A E x - (gauss A E x ⬝ᵥ shiftConnection N A x)

def diffeoBoundary (N : Shift) (A E : Form1) (x : V3) : ℝ := ∑ a,
  deriv (fun t => E a (coordLine x a t) ⬝ᵥ shiftConnection N A (coordLine x a t)) 0

theorem cotangent_diffeo_density (N : Shift) (A E : Form1) (x : V3)
    (hN : shiftRegular N x) (hA : ChartRegular A x) (hE : ChartRegular E x) :
    potentialPair (fun a => E a x) (lieConnection N A x) =
      improvedConstraint N A E x + diffeoBoundary N A E x := by
  have d (a : Coord) := (hasDerivAlong_dot A (E a) (shiftConnection N A) x a
      (hE a a) (shiftConnection_regular N A x a hN hA)).deriv
  simp only [potentialPair, lieConnection_cartan N A x _ hN hA, improvedConstraint, vectorConstraint,
    gauss, diffeoBoundary, d, Fin.sum_univ_three, add_dotProduct, dotProduct_add]
  ring

#print axioms lieConnection_cartan
#print axioms cotangent_diffeo_density
end
end LQG.Canonical
