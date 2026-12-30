import LQG.Canonical.TriadGauss

/-!
# Spin-connection variation as an actual spatial divergence
With D = d + Γ×, D e = 0 and D(δe) + δΓ×e = 0, the pointwise identity is
  2 Eᵃ·δΓₐ = ∂ₐ (εᵃᵇᶜ e_b·δe_c).
The boundary term is retained, not silently dropped. This checks the local physical reason
why the time-gauge Holst canonical potential and the extrinsic-curvature potential agree
in the bulk; boundary conditions / corner modes belong to a separate problem.
Conventions as in BarberoCurvature; see Holst https://arxiv.org/html/gr-qc/9511026v1 Eqs. (5–6).
-/
namespace LQG.Canonical
open Matrix
noncomputable section

theorem dot_invariant (z u v : V3) : ((z ⨯₃ u) ⬝ᵥ v) + (u ⬝ᵥ z ⨯₃ v) = 0 := by
  rw [dotProduct_comm (z ⨯₃ u) v, triple_product_permutation v z u,
    triple_product_permutation z u v, ← cross_anticomm v z, dotProduct_neg]
  abel

theorem hasDerivAlong_dot (Γ : Form1) (f g : Field) (x : V3) (a : Coord)
    (hf : RegularIn f x a) (hg : RegularIn g x a) :
    HasDerivAt (fun t => f (coordLine x a t) ⬝ᵥ g (coordLine x a t))
      ((covDerivative Γ f x a ⬝ᵥ g x) + (f x ⬝ᵥ covDerivative Γ g x a)) 0 := by
  have hp (i : Coord) : HasDerivAt (fun t => f (coordLine x a t) i * g (coordLine x a t) i)
      (dCoord f x a i * g x i + f x i * dCoord g x a i) 0 := by
    simpa only [coordLine_zero, dCoord] using (hf i).hasDerivAt.fun_mul (hg i).hasDerivAt
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hp i)
  have hv := dot_invariant (Γ a x) (f x) (g x)
  have hz : (covDerivative Γ f x a ⬝ᵥ g x) + (f x ⬝ᵥ covDerivative Γ g x a) =
      (dCoord f x a ⬝ᵥ g x) + (f x ⬝ᵥ dCoord g x a) := by
    simp only [covDerivative, add_dotProduct, dotProduct_add]; linarith
  rw [hz]
  simpa only [dotProduct, Finset.sum_add_distrib] using hs

def boundaryCurrent (e v : Form1) (a b : Coord) (x : V3) : ℝ :=
  e a x ⬝ᵥ v b x - e b x ⬝ᵥ v a x

def currentD (e v : Form1) (x : V3) (a b c : Coord) : ℝ :=
  deriv (fun t => boundaryCurrent e v b c (coordLine x a t)) 0

def boundaryDivergence (e v : Form1) (x : V3) : ℝ :=
  currentD e v x 0 1 2 + currentD e v x 1 2 0 + currentD e v x 2 0 1

def linearizedCartan (Γ e v : Form1) (B : FiberForm) (x : V3) : Prop :=
  ∀ a b, covCurl Γ v x a b = B b ⨯₃ e a x - B a ⨯₃ e b x

def potentialPair (E q : FiberForm) : ℝ := ∑ a, E a ⬝ᵥ q a

private theorem divergence_cartan (Γ e v : Form1) (x : V3)
    (he : ChartRegular e x) (hv : ChartRegular v x) :
    boundaryDivergence e v x =
      ((covCurl Γ e x 0 1 ⬝ᵥ v 2 x) - (e 0 x ⬝ᵥ covCurl Γ v x 1 2)) +
      ((covCurl Γ e x 1 2 ⬝ᵥ v 0 x) - (e 1 x ⬝ᵥ covCurl Γ v x 2 0)) +
      ((covCurl Γ e x 2 0 ⬝ᵥ v 1 x) - (e 2 x ⬝ᵥ covCurl Γ v x 0 1)) := by
  have d (a b c : Coord) : currentD e v x a b c =
      ((covDerivative Γ (e b) x a ⬝ᵥ v c x) + (e b x ⬝ᵥ covDerivative Γ (v c) x a)) -
      ((covDerivative Γ (e c) x a ⬝ᵥ v b x) + (e c x ⬝ᵥ covDerivative Γ (v b) x a)) :=
    ((hasDerivAlong_dot Γ (e b) (v c) x a (he a b) (hv a c)).fun_sub
     (hasDerivAlong_dot Γ (e c) (v b) x a (he a c) (hv a b))).deriv
  simp only [boundaryDivergence, d, covCurl, sub_dotProduct, dotProduct_sub]
  ring

/-- Intrinsic spin-connection term is half the divergence. Proved from the regular
coframe, pointwise torsion-free equation and its linearization; independent of any
lower-dimensional homogeneous truncation. -/
theorem spinConnection_variation_divergence (Γ e v : Form1) (B : FiberForm) (x : V3)
    (he : ChartRegular e x) (hv : ChartRegular v x)
    (ht : ∀ a b, covCurl Γ e x a b = 0) (hl : linearizedCartan Γ e v B x) :
    boundaryDivergence e v x = 2 * potentialPair (fun a => triadFlux e a x) B := by
  unfold linearizedCartan at hl
  rw [divergence_cartan Γ e v x he hv]
  simp only [ht, hl, zero_dotProduct, zero_sub, dotProduct_sub, potentialPair, Fin.sum_univ_three]
  change -(e 0 x ⬝ᵥ B 2 ⨯₃ e 1 x - e 0 x ⬝ᵥ B 1 ⨯₃ e 2 x) +
         -(e 1 x ⬝ᵥ B 0 ⨯₃ e 2 x - e 1 x ⬝ᵥ B 2 ⨯₃ e 0 x) +
         -(e 2 x ⬝ᵥ B 1 ⨯₃ e 0 x - e 2 x ⬝ᵥ B 0 ⨯₃ e 1 x) =
      2 * ((e 1 x ⨯₃ e 2 x ⬝ᵥ B 0) + (e 2 x ⨯₃ e 0 x ⬝ᵥ B 1) + (e 0 x ⨯₃ e 1 x ⬝ᵥ B 2))
  have swap (u w b : V3) : u ⬝ᵥ b ⨯₃ w = -(u ⨯₃ w ⬝ᵥ b) := by
    rw [dotProduct_comm (u ⨯₃ w) b, triple_product_permutation u b w,
      ← cross_anticomm u w, dotProduct_neg]
  have cyc (u w b : V3) : w ⬝ᵥ b ⨯₃ u = (u ⨯₃ w ⬝ᵥ b) := by
    rw [dotProduct_comm (u ⨯₃ w) b, triple_product_permutation w b u]
  rw [swap (e 0 x) (e 1 x), cyc (e 2 x) (e 0 x),
      swap (e 1 x) (e 2 x), cyc (e 0 x) (e 1 x),
      swap (e 2 x) (e 0 x), cyc (e 1 x) (e 2 x)]
  ring

/-- AB and extrinsic-curvature canonical one-form densities differ by the explicit
spatial divergence. Specializing to a boundaryless integral is not assumed here. -/
theorem barbero_potential_density (Γ e v : Form1) (B dK : FiberForm) (x : V3) (κ γ : ℝ)
    (hκ : κ ≠ 0) (hγ : γ ≠ 0) (he : ChartRegular e x) (hv : ChartRegular v x)
    (ht : ∀ a b, covCurl Γ e x a b = 0) (hl : linearizedCartan Γ e v B x) :
    potentialPair (fun a => triadFlux e a x) (fun a => B a + γ • dK a) / (κ*γ) =
      potentialPair (fun a => triadFlux e a x) dK / κ + boundaryDivergence e v x / (2*κ*γ) := by
  rw [spinConnection_variation_divergence Γ e v B x he hv ht hl]
  simp only [potentialPair, dotProduct_add, dotProduct_smul, Fin.sum_univ_three, smul_eq_mul]
  field_simp; ring

#print axioms spinConnection_variation_divergence
#print axioms barbero_potential_density
end
end LQG.Canonical
