import LQG.Canonical.BarberoCurvature

/-! # Torsion-free densitized triad and the Gauss constraint
The connection and co-triad are actual fields on a chart. Prove DΓ·E=0 from covariant
torsion zero, then identify the AB Gauss equation at a nondegenerate triad with symmetry
of K_ab, not an extra condition on ADM data. All equations are unsmeared, local, classical.
See Holst (1996) https://arxiv.org/html/gr-qc/9511026v1. -/
namespace LQG.Canonical
open Matrix
noncomputable section

def fiberFlux (e : FiberForm) : FiberForm :=
  ![e 1 ⨯₃ e 2, e 2 ⨯₃ e 0, e 0 ⨯₃ e 1]

def triadFlux (e : Form1) : Form1 := fun a x => fiberFlux (fun b => e b x) a

def gauss (A E : Form1) (x : V3) : V3 := ∑ a, covDerivative A (E a) x a

def extrinsicGauss (K E : FiberForm) : V3 := ∑ a, K a ⨯₃ E a

/-- Directional product rule, explicitly from real derivatives. -/
theorem dCoord_cross (f g : Field) (x : V3) (a : Coord) (hf : RegularIn f x a)
    (hg : RegularIn g x a) :
    dCoord (fun y => f y ⨯₃ g y) x a = dCoord f x a ⨯₃ g x + f x ⨯₃ dCoord g x a := by
  have d (i j k l : Coord) :
      deriv (fun t => f (coordLine x a t) i * g (coordLine x a t) j -
        f (coordLine x a t) k * g (coordLine x a t) l) 0 =
      dCoord f x a i * g x j + f x i * dCoord g x a j -
        (dCoord f x a k * g x l + f x k * dCoord g x a l) := by
    have h := (((hf i).hasDerivAt.fun_mul (hg j).hasDerivAt).fun_sub
      ((hf k).hasDerivAt.fun_mul (hg l).hasDerivAt)).deriv
    simpa only [coordLine_zero, dCoord] using h
  funext i
  fin_cases i
  · change deriv (fun t => f (coordLine x a t) 1 * g (coordLine x a t) 2 -
        f (coordLine x a t) 2 * g (coordLine x a t) 1) 0 =
        (dCoord f x a 1 * g x 2 - dCoord f x a 2 * g x 1) +
        (f x 1 * dCoord g x a 2 - f x 2 * dCoord g x a 1)
    rw [d 1 2 2 1]; ring
  · change deriv (fun t => f (coordLine x a t) 2 * g (coordLine x a t) 0 -
        f (coordLine x a t) 0 * g (coordLine x a t) 2) 0 =
        (dCoord f x a 2 * g x 0 - dCoord f x a 0 * g x 2) +
        (f x 2 * dCoord g x a 0 - f x 0 * dCoord g x a 2)
    rw [d 2 0 0 2]; ring
  · change deriv (fun t => f (coordLine x a t) 0 * g (coordLine x a t) 1 -
        f (coordLine x a t) 1 * g (coordLine x a t) 0) 0 =
        (dCoord f x a 0 * g x 1 - dCoord f x a 1 * g x 0) +
        (f x 0 * dCoord g x a 1 - f x 1 * dCoord g x a 0)
    rw [d 0 1 1 0]; ring

theorem covDerivative_cross (Γ : Form1) (f g : Field) (x : V3) (a : Coord)
    (hf : RegularIn f x a) (hg : RegularIn g x a) :
    covDerivative Γ (fun y => f y ⨯₃ g y) x a =
    covDerivative Γ f x a ⨯₃ g x + f x ⨯₃ covDerivative Γ g x a := by
  simp only [covDerivative, dCoord_cross f g x a hf hg, leibniz_cross (Γ a x) (f x) (g x),
    map_add, LinearMap.add_apply]
  abel

theorem gauss_compatible (Γ e : Form1) (x : V3) (he : ChartRegular e x)
    (ht : ∀ a b, covCurl Γ e x a b = 0) : gauss Γ (triadFlux e) x = 0 := by
  have D (a b : Coord) : covDerivative Γ (e b) x a = covDerivative Γ (e a) x b :=
    sub_eq_zero.mp (ht a b)
  simp only [gauss, Fin.sum_univ_three]
  change covDerivative Γ (fun y => e 1 y ⨯₃ e 2 y) x 0 +
    covDerivative Γ (fun y => e 2 y ⨯₃ e 0 y) x 1 +
    covDerivative Γ (fun y => e 0 y ⨯₃ e 1 y) x 2 = 0
  rw [covDerivative_cross Γ _ _ x 0 (he 0 1) (he 0 2),
      covDerivative_cross Γ _ _ x 1 (he 1 2) (he 1 0),
      covDerivative_cross Γ _ _ x 2 (he 2 0) (he 2 1), D 0 1, D 0 2, D 1 2]
  rw [← cross_anticomm (covDerivative Γ (e 0) x 1) (e 2 x),
      ← cross_anticomm (e 1 x) (covDerivative Γ (e 0) x 2),
      ← cross_anticomm (covDerivative Γ (e 1) x 2) (e 0 x)]
  abel

theorem gauss_connection_shift (Γ K E : Form1) (x : V3) (γ : ℝ) :
    gauss (connection Γ K γ) E x =
      gauss Γ E x + γ • extrinsicGauss (fun a => K a x) (fun a => E a x) := by
  simp only [gauss, extrinsicGauss, Fin.sum_univ_three, covDerivative, connection,
    map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

def skewComponents (e K : FiberForm) : V3 :=
  ![K 2 ⬝ᵥ e 1 - K 1 ⬝ᵥ e 2, K 0 ⬝ᵥ e 2 - K 2 ⬝ᵥ e 0, K 1 ⬝ᵥ e 0 - K 0 ⬝ᵥ e 1]

theorem extrinsicGauss_skew (e K : FiberForm) :
    extrinsicGauss K (fiberFlux e) = ∑ a, skewComponents e K a • e a := by
  simp only [extrinsicGauss, Fin.sum_univ_three, fiberFlux, skewComponents, cons_val,
    cross_cross_eq_smul_sub_smul', dotProduct_comm]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- Nondegeneracy enters only in extracting the three skew components from a zero
linear combination of coframe rows. -/
theorem extrinsicGauss_zero_iff (e K : FiberForm) (hi : LinearIndependent ℝ e) :
    extrinsicGauss K (fiberFlux e) = 0 ↔ ∀ a b, K a ⬝ᵥ e b = K b ⬝ᵥ e a := by
  rw [extrinsicGauss_skew]
  constructor
  · intro h
    have hz := Fintype.linearIndependent_iff.mp hi (skewComponents e K) h
    have ha := hz 0; have hb := hz 1; have hc := hz 2
    simp [skewComponents, sub_eq_zero] at ha hb hc
    intro a b
    fin_cases a <;> fin_cases b <;> first | rfl | assumption | symm; assumption
  · intro h
    apply Finset.sum_eq_zero
    intro a _
    have hz : skewComponents e K a = 0 := by
      fin_cases a <;> simp [skewComponents, h 2 1, h 0 2, h 1 0]
    rw [hz, zero_smul]

theorem barbero_gauss_iff_ADM_symmetry (Γ K e : Form1) (x : V3) (γ : ℝ)
    (hγ : γ ≠ 0) (hr : ChartRegular e x) (ht : ∀ a b, covCurl Γ e x a b = 0)
    (hi : LinearIndependent ℝ (fun a => e a x)) :
    gauss (connection Γ K γ) (triadFlux e) x = 0 ↔
      ∀ a b, K a x ⬝ᵥ e b x = K b x ⬝ᵥ e a x := by
  rw [gauss_connection_shift, gauss_compatible Γ e x hr ht, zero_add]
  change γ • extrinsicGauss (fun a => K a x) (fiberFlux (fun a => e a x)) = 0 ↔ _
  simpa [hγ] using (extrinsicGauss_zero_iff (fun a => e a x) (fun a => K a x) hi)

#print axioms gauss_compatible
#print axioms barbero_gauss_iff_ADM_symmetry
end
end LQG.Canonical
