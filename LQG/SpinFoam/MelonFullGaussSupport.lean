import LQG.SpinFoam.GeneralNodeWard
import LQG.SpinFoam.MelonPhysicalRanks
import LQG.SpinFoam.MelonBoundaryThickening
import LQG.SpinFoam.MelonReducedAbel

/-! Genuine rank support of the two-vertex finite-label amplitude. A
positive kinematic rank is necessary for the actual EPRL term, not
merely for the auxiliary SU2 intertwiner count. If any of the four
sewn-node invariant dimensions vanishes the complete physical
Lorentzian vertex vanishes for all sixteen coherent resolutions.
The vacuum cut-coordinate chart then indexes every possibly nonzero
vacuum-exterior term in the genuine spin sum. -/
namespace LQG.SpinFoam.Melon
open MeasureTheory Complex Finset Edge
noncomputable section

lemma vertex_node_support (γ : ℝ) (D : Boundary) (c : ℕ) (a : Fin 4)
    (v : finiteVertex γ D c ≠ 0) :
    0 < labelRank D.twoSpin a.castSucc := by
  by_contra! h
  have bad : ¬fourAdmissible (nodeSpins a.castSucc D 0) (nodeSpins a.castSucc D 1)
      (nodeSpins a.castSucc D 2) (nodeSpins a.castSucc D 3) := by
    intro H
    have R := (nonzero_intertwiner_iff (nodeSpins a.castSucc D)).mpr H
    change 0 < labelRank D.twoSpin a.castSucc at R
    omega
  exact v (zero_bad_node a γ D c bad)

lemma individual_support (γ : ℝ) (b : External→ℕ) (A B : Boundary) (ca cb : ℕ)
    (n : Melon.Spins) (a : Fin 4) (h : pairTerm γ b A B ca cb n ≠ 0) :
    0 < labelRank (degreeAt n b) a.castSucc := by
  by_contra! hn
  have Z (u : Rays) : finiteVertex γ (boundary n b A u) ca = 0 := by
    by_contra hz
    have R := vertex_node_support γ (boundary n b A u) ca a hz
    change 0<labelRank (degreeAt n b) a.castSucc at R
    omega
  apply h
  unfold pairTerm
  simp only [Z,map_zero,zero_mul,integral_zero,mul_zero]

theorem full_gauss_support (γ : ℝ) (b : External→ℕ) (A B : Boundary) (ca cb : ℕ)
    (n : Melon.Spins) (h : pairTerm γ b A B ca cb n ≠ 0) :
    0 < trueSewnRank n b := by
  unfold trueSewnRank
  exact prod_pos (fun a _ => individual_support γ b A B ca cb n a h)

theorem actual_vacuum_rank_one (γ : ℝ) (A B : Boundary) (ca cb : ℕ)
    (n : Melon.Spins) (h : pairTerm γ (fun _=>0) A B ca cb n ≠ 0) :
    BulkParity.sewnRank BulkParity.vacuumBoundary (integerLabels n)=1 := by
  have P := full_gauss_support γ (fun _=>0) A B ca cb n h
  have U := physical_channel_cap n (fun _=>0)
  rw [true_rank_eq] at P U
  change 0 < BulkParity.sewnRank BulkParity.vacuumBoundary (integerLabels n) at P
  change BulkParity.sewnRank BulkParity.vacuumBoundary (integerLabels n)≤1 at U
  omega

theorem actual_vacuum_coordinates (γ : ℝ) (A B : Boundary) (ca cb : ℕ)
    (n : Melon.Spins) (h : pairTerm γ (fun _=>0) A B ca cb n ≠ 0) :
    ∃ t : BulkParity.CutChart, BulkParity.labelFromChart t=integerLabels n ∧
      ∀ s : BulkParity.CutChart, BulkParity.labelFromChart s=integerLabels n→s=t := by
  have H := actual_vacuum_rank_one γ A B ca cb n h
  refine ⟨BulkParity.chartFromLabel (integerLabels n),BulkParity.label_write _ H,?_⟩
  intro s hs
  rw [←hs,BulkParity.label_read]

#print axioms full_gauss_support
#print axioms actual_vacuum_coordinates
end
end LQG.SpinFoam.Melon
