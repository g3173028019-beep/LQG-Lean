import LQG.Canonical.HeldConnectionGenerator

/-! # Cancellation of the rational Γ contribution inside E·K
Componentwise Γ involves inverse triads, but the contraction E·Γ equals
−½ Σ_cyclic e_a·(de)_bc. Consequently the *full fixed-A generator* is a
quadratic polynomial along affine coframe paths, on their nondegenerate region.
This is what permits a justified derivative after integration in the next step.
-/
namespace LQG.Canonical
open Matrix
noncomputable section

theorem spinTrace_pair (p B : FiberForm) :
    cyclicPair p (pairVar p B)=2*fiberPair (fiberFlux p) B := by
  have rot (u v w : V3) : u ⬝ᵥ (v ⨯₃ w)=(w ⨯₃ u) ⬝ᵥ v := by
    rw [triple_product_permutation, dotProduct_comm]
  have same (u w v : V3) : u ⬝ᵥ (w ⨯₃ v)=(u ⨯₃ w) ⬝ᵥ v := by
    rw [dotProduct_comm (u ⨯₃ w), triple_product_permutation v u w]
  simp only [cyclicPair,pairVar,fiberPair,fiberFlux,Fin.sum_univ_three,cons_val,dotProduct_add]
  rw [rot (p 0) (B 1),same (p 0) (p 1),rot (p 1) (B 2),same (p 1) (p 2),
    rot (p 2) (B 0),same (p 2) (p 0)]
  ring

theorem spinTrace_potential (e : Form1) (x : V3) (hn : fiberDet (fun i=>e i x)≠0) :
    fiberPair (triadAt e x) (fun i=>canonicalGamma e i x) =
      -cyclicPair (fun i=>e i x) (bareCurl e x)/2 := by
  let p : FiberForm := fun i=>e i x
  let B : FiberForm := fun i=>canonicalGamma e i x
  have hu (a b : Coord) : pairVar p B a b = -bareCurl e x a b := by
    have h := canonicalGamma_torsion e x hn a b
    rw [cartan_as_pair] at h
    exact eq_neg_of_add_eq_zero_right h
  have h := spinTrace_pair p B
  simp only [cyclicPair,hu,dotProduct_neg] at h
  change fiberPair (fiberFlux p) B = -cyclicPair p (bareCurl e x)/2
  unfold cyclicPair; linarith

def generatorPolynomial (A e : Form1) (γ : ℝ) (x : V3) : ℝ := γ⁻¹ *
  (fiberPair (triadAt e x) (fun i=>A i x)+cyclicPair (fun i=>e i x) (bareCurl e x)/2)

theorem generator_eq_polynomial (A e : Form1) (γ : ℝ) (x : V3)
    (hn : fiberDet (fun i=>e i x)≠0) :
    generatorDensity A e γ x = generatorPolynomial A e γ x := by
  have ht := spinTrace_potential e x hn
  have hd : generatorDensity A e γ x = γ⁻¹*(fiberPair (triadAt e x) (fun i=>A i x)-
      fiberPair (triadAt e x) (fun i=>canonicalGamma e i x)) := by
    simp only [generatorDensity,fiberPair,fixedK,dotProduct_smul,smul_eq_mul,dotProduct_sub,
      Fin.sum_univ_three]; ring
  rw [hd,ht,generatorPolynomial]; ring

def generatorLinear (A e v : Form1) (γ : ℝ) (x : V3) : ℝ := γ⁻¹ *
  (fiberPair (cofVar (fun i=>e i x) (fun i=>v i x)) (fun i=>A i x)+
    (cyclicPair (fun i=>e i x) (bareCurl v x)+cyclicPair (fun i=>v i x) (bareCurl e x))/2)

theorem generator_path_polynomial (A e v : Form1) (γ : ℝ) (x : V3)
    (he : ChartRegular e x) (hv : ChartRegular v x) (t : ℝ) :
    generatorPolynomial A (connection e v t) γ x =
      generatorPolynomial A e γ x + t*generatorLinear A e v γ x + t^2*generatorPolynomial A v γ x := by
  have hFlux (i : Coord) : triadAt (connection e v t) x i = triadAt e x i +
      t • cofVar (fun j=>e j x) (fun j=>v j x) i + t^2 • triadAt v x i :=
    cof_path _ _ t i
  simp only [generatorPolynomial,generatorLinear,cyclicPair,fiberPair,Fin.sum_univ_three,
    hFlux,bareCurl_affine e v x he hv,connection,add_dotProduct,dotProduct_add,
    smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

theorem coefficient_fixedA (A e v : Form1) (γ : ℝ) (hγ : γ≠0) (x : V3)
    (he : ChartRegular e x) (hv : ChartRegular v x) (hn : fiberDet (fun i=>e i x)≠0) :
    generatorLinear A e v γ x = fiberPair (fun i=>fixedK A e γ i x)
      (cofVar (fun i=>e i x) (fun i=>v i x)) - boundaryDivergence e v x/(2*γ) := by
  let pt := fun t i=>connection e v t i x
  have hpt (i : Coord) : pathC1 (fun t=>pt t i) := by
    intro j; dsimp [pt,connection]; fun_prop
  have hh := (pathDetDiff pt hpt).continuousAt
  have h0 : fiberDet (pt 0) ≠ 0 := by simpa [pt,connection] using hn
  have hnear : ∀ᶠ t in nhds (0:ℝ), fiberDet (pt t) ≠ 0 :=
    (hh.ne_iff_eventually_ne (show ContinuousAt (fun _:ℝ => (0:ℝ)) 0 from continuousAt_const)).1 h0
  have hd : HasDerivAt (fun t=>generatorPolynomial A (connection e v t) γ x)
      (generatorLinear A e v γ x) 0 := by
    simp_rw [generator_path_polynomial A e v γ x he hv]
    simpa using (((hasDerivAt_const (0:ℝ) (generatorPolynomial A e γ x)).fun_add
       ((hasDerivAt_id' (0:ℝ)).mul_const (generatorLinear A e v γ x))).fun_add
       ((hasDerivAt_pow 2 (0:ℝ)).mul_const (generatorPolynomial A v γ x)))
  apply (hd.congr_of_eventuallyEq _).unique (generator_density_rate A e v γ x hγ he hv hn)
  filter_upwards [hnear] with t ht
  exact generator_eq_polynomial A _ γ x ht

#print axioms spinTrace_potential
#print axioms coefficient_fixedA
end
end LQG.Canonical
