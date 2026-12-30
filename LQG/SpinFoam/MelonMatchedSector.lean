import LQG.SpinFoam.MelonPhysicalMoment
import LQG.SpinFoam.AllSpinEnvelope

/-! Two disjoint internal faces suppress **both** Lorentzian vertices
in a melanonic self-energy term. The estimate is uniform in all six
bulk spins and all coherent resolutions. The coherent sewing contributes
two powers of d on internal links before this estimate, and the physical
face weight contributes one further power. No oscillatory cancellation
between different spin assignments has been used. -/
namespace LQG.SpinFoam.Melon
open Complex Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section

def matchedDegree (e f i : Internal) : ℕ := if i ∈ ({e,f} : Finset _) then 1 else 3

lemma cancel_matched_dims (e f : Internal) (h : e ≠ f) (n : Spins) :
    (∏ i, dim (n i) ^ matchedDegree e f i) * (dim (n e) * dim (n f)) ^ 2 =
      ∏ i, dim (n i)^3 := by
  classical
  let S : Finset Internal := {e,f}
  have E : (∏ i : Internal, if i ∈ S then dim (n i)^2 else 1) =
      (dim (n e)*dim (n f))^2 := by
    rw [prod_ite_mem_eq]
    simp [S,prod_pair h,mul_pow]
  rw [← E,← prod_mul_distrib]
  apply prod_congr rfl; intro i _
  by_cases hi : i ∈ S
  · simp only [matchedDegree,show i ∈ ({e,f} : Finset _) from hi,if_true,hi,pow_one]
    ring
  · simp only [matchedDegree,show i ∉ ({e,f} : Finset _) from hi,if_false,hi,mul_one]

lemma sewn_weight (n : Spins) (b : External → ℕ) :
    faceWeight n * sewWeight n b = extDims b * ∏ i : Internal, dim (n i)^3 := by
  rw [weights,faceWeight,extDims,← prod_pow,← prod_pow];ring

def matchingConstant (b : External → ℕ) : ℝ := extDims b * Magnetic.universalConstant^2

lemma matched_sector (γ : ℝ) (b : External → ℕ) (A B : Boundary) (ca cb : ℕ)
    (n : Spins) (e f : Internal) (apart : Magnetic.apart e f) :
    ‖pairTerm γ b A B ca cb n‖ ≤ matchingConstant b *
      ∏ i : Internal, dim (n i) ^ matchedDegree e f i := by
  let s := dim (n e)*dim (n f)
  have sp : 0 < s := mul_pos (dim_pos _) (dim_pos _)
  have bound (D : Boundary) (c : ℕ) (u : Rays) :
      ‖finiteVertex γ (boundary n b D u) c‖ ≤ Magnetic.universalConstant/s := by
    apply (Magnetic.signed_bounded ..).trans
    simpa only [Magnetic.universalConstant,s,dim,boundary,degree_in] using
      Magnetic.matched_inverse_dimensions γ (boundary n b D u) apart
  have m (u : Rays) : ‖conj (finiteVertex γ (boundary n b A u) ca) *
        finiteVertex γ (boundary n b B u) cb‖ ≤ (Magnetic.universalConstant/s)^2 := by
    rw [norm_mul,norm_conj,pow_two]
    exact mul_le_mul (bound A ca u) (bound B cb u) (norm_nonneg _)
      (div_nonneg Magnetic.universal_pos sp.le)
  have im := norm_integral_le_of_norm_le_const (μ := U) (ae_of_all U m)
  have im' : ‖∫ u, conj (finiteVertex γ (boundary n b A u) ca) *
      finiteVertex γ (boundary n b B u) cb ∂U‖ ≤ (Magnetic.universalConstant/s)^2 := by
    simpa using im
  have W : 0 ≤ faceWeight n * sewWeight n b := by
    unfold faceWeight sewWeight; exact mul_nonneg (prod_nonneg (fun _ _ => (dim_pos _).le))
      (prod_nonneg (fun _ _ => (dim_pos _).le))
  have hne : e ≠ f := fun E => Magnetic.apart_ne apart (congrArg Subtype.val E)
  rw [pairTerm,norm_mul,norm_real,Real.norm_of_nonneg W]
  apply (mul_le_mul_of_nonneg_left im' W).trans_eq
  rw [sewn_weight,←cancel_matched_dims e f hne n,matchingConstant]
  change _ * (_ * s^2) * (_/s)^2 = _
  field_simp [sp.ne'];ring

#print axioms matched_sector
end
end LQG.SpinFoam.Melon
