import LQG.SpinFoam.MelonGaussReducedPhysicalAbel

/-! The Gauss-reduced rational integrand's possible singularities are
controlled by its three-/four-face cut products, not by individual
face returns. For a fixed distance from all actual chart poles,
the entire weighted moment kernel is uniformly dominated,
including the unbounded Lorentzian integrations. The proof below
keeps the degree-18 polynomial moment finite and explicit. -/
namespace LQG.SpinFoam.Melon
open Complex MeasureTheory Filter Finset Set
open scoped Topology
noncomputable section

def momentBound (k : ℕ) (s : ℝ) : ℝ :=
  ∑j ∈ range (k+1), (Nat.stirlingSecond k j:ℝ)*(j.factorial:ℝ)/s^(j+1)

lemma moment_bound_nonneg (k : ℕ) {s : ℝ} (h : 0<s) : 0≤momentBound k s := by
  unfold momentBound;positivity

lemma geom_moment_bound (k : ℕ) (s : ℝ) (s0 : 0<s) (w : ℂ)
    (hw : ‖w‖≤1) (hs : s≤‖1-w‖) :
    ‖geometricMoment k w‖≤momentBound k s := by
  unfold geometricMoment momentBound
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j _
  simp only [norm_div,norm_mul,norm_pow,Complex.norm_natCast]
  exact div_le_div₀ (by positivity)
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hw))
    (by positivity) (pow_le_pow_left₀ s0.le hs _)

variable {J : Type*} [Fintype J] [DecidableEq J]

def sectorBound (c : Internal→ℕ) (A : Internal→J→ℕ) (s : ℝ) : ℝ :=
  ∑σ:Selection J,‖coefficient c A σ‖*∏j,momentBound (multiplicity σ j) s

lemma sector_bound_nonneg (c : Internal→ℕ) (A : Internal→J→ℕ) (s : ℝ) (h : 0<s) :
    0≤sectorBound c A s := sum_nonneg fun _ _=>mul_nonneg (norm_nonneg _)
      (prod_nonneg fun j _=>moment_bound_nonneg _ h)

lemma sector_bound (c : Internal→ℕ) (A : Internal→J→ℕ) (s : ℝ) (s0 : 0<s) (w : J→ℂ)
    (hw : ∀j,‖w j‖≤1) (hs : ∀j,s≤‖1-w j‖) :
    ‖sectorRational c A w‖≤sectorBound c A s := by
  unfold sectorRational sectorBound
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro σ _
  rw [norm_mul,norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun j _=>geom_moment_bound _ s s0 _ (hw j) (hs j))

lemma multiplier_radial (z : Internal→ℂ) (A : Internal→J→ℕ) (q : ℝ) (j : J) :
    multiplier (fun e=>(q:ℂ)*z e) A j =
      ((q^(∑e:Internal,A e j):ℝ):ℂ)*multiplier z A j := by
  simp only [multiplier,mul_pow,prod_mul_distrib,ofReal_pow,prod_pow_eq_pow_sum]

lemma multiplier_unit (z : Internal→ℂ) (hz : ∀e,‖z e‖≤1) (A : Internal→J→ℕ) (j : J) :
    ‖multiplier z A j‖≤1 := by
  simpa only [one_pow] using multiplier_bound z A j 1 (by norm_num) hz

lemma radial_cut_sep (z : Internal→ℂ) (hz : ∀e,‖z e‖≤1) (A : Internal→J→ℕ) (j : J)
    (q s : ℝ) (q0 : 0≤q) (q1 : q≤1) (sep : s≤‖1-multiplier z A j‖) :
    s/2≤‖1-multiplier (fun e=>(q:ℂ)*z e) A j‖ := by
  rw [multiplier_radial]
  have H := radial_denominator (q^(∑e:Internal,A e j)) (pow_nonneg q0 _)
    (pow_le_one₀ q0 q1) (multiplier_unit z hz A j)
  linarith

def cutAway (γ s : ℝ) : Set XY :=
  {t | (∀j:Fin 4,s≤‖1-multiplier (returnPhase γ t) apexA j‖) ∧
       ∀k:Fin 3,∀j:Fin 6,s≤‖1-multiplier (returnPhase γ t) (sectorA k) j‖}

def cutBound (s : ℝ) : ℝ :=
  sectorBound (fun _=>0) apexA s + ∑ k:Fin 3,sectorBound (sectorC k) (sectorA k) s

lemma face_monomial_unit (z : Internal→ℂ) (hz : ∀e,‖z e‖≤1) (n : Melon.Spins) :
    ‖faceMonomial z n‖≤1 := by
  unfold faceMonomial;rw [norm_prod]
  exact prod_le_one₀ (fun _ _=>norm_nonneg _) (fun e _=>by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) (hz e))

lemma cut_radial_bound (γ s q : ℝ) (s0 : 0<s) (q0 : 0≤q) (q1 : q≤1) (t : XY)
    (ht : t∈cutAway γ s) : ‖cutRational (fun e=>(q:ℂ)*returnPhase γ t e)‖≤cutBound (s/2) := by
  let z:=fun e=>(q:ℂ)*returnPhase γ t e
  have z1(e:Internal):‖z e‖≤1 := by
    unfold z;rw [norm_mul,norm_real,Real.norm_of_nonneg q0]
    exact mul_le_one₀ q1 (norm_nonneg _) (return_contraction γ t e)
  have A := sector_bound (fun _=>0) apexA (s/2) (by positivity) (multiplier z apexA)
    (multiplier_unit z z1 apexA) (fun j=>radial_cut_sep _ (return_contraction γ t) apexA j q s q0 q1 (ht.1 j))
  have P (k : Fin 3) : ‖faceMonomial z (sectorC k)*
      sectorRational (sectorC k) (sectorA k) (multiplier z (sectorA k))‖≤sectorBound (sectorC k) (sectorA k) (s/2) := by
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (face_monomial_unit z z1 (sectorC k))).trans
    exact sector_bound (sectorC k) (sectorA k) (s/2) (by positivity) _ (multiplier_unit z z1 _)
      (fun j=>radial_cut_sep _ (return_contraction γ t) (sectorA k) j q s q0 q1 (ht.2 k j))
  change ‖cutRational z‖≤_
  unfold cutRational cutBound
  apply (norm_add_le ..).trans
  exact add_le_add A ((norm_sum_le _ _).trans (sum_le_sum fun k _=>P k))

#print axioms cut_radial_bound
end
end LQG.SpinFoam.Melon
