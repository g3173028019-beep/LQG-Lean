import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Exact oscillator coefficient rows, with all occupation numbers, for the
Gowdy creation/annihilation weights and massive MS vacuum/pair construction.
The spectator Hilbert factor is arbitrary; no occupation cutoff occurs in
the number-graph identities. -/
namespace LQG.Phenomenology.HybridFockOccupationRepair
open scoped BigOperators InnerProductSpace

section NumberGraph
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The actual normalized annihilation row in the occupation number basis. -/
noncomputable def annihilate (f : ℕ → H) (n : ℕ) : H :=
  Real.sqrt ((n : ℝ)+1) • f (n+1)

/-- The actual normalized creation row, including zero vacuum input row. -/
noncomputable def create (f : ℕ → H) : ℕ → H
  | 0 => 0
  | n+1 => Real.sqrt ((n : ℝ)+1) • f n

theorem annihilate_sq (f : ℕ → H) (n : ℕ) :
    ‖annihilate f n‖^2 = ((n : ℝ)+1)*‖f (n+1)‖^2 := by
  rw [annihilate, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by positivity)]
theorem create_sq (f : ℕ → H) (n : ℕ) :
    ‖create f (n+1)‖^2 = ((n : ℝ)+1)*‖f n‖^2 := by
  rw [create, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by positivity)]

/-- Every vector in the genuine number-form graph has an actual square
summable annihilation row; its norm squared is the exact occupation moment,
not a formal commutator identity. -/
theorem annihilate_number_graph (f : ℕ → H)
    (hN : Summable (fun n : ℕ => (n : ℝ)*‖f n‖^2)) :
    Summable (fun n : ℕ => ‖annihilate f n‖^2) ∧
      (∑' n : ℕ, ‖annihilate f n‖^2) = ∑' n : ℕ, (n : ℝ)*‖f n‖^2 := by
  have hshift : Summable (fun n : ℕ => ((n : ℝ)+1)*‖f (n+1)‖^2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hN
  refine ⟨hshift.congr (fun n : ℕ => (annihilate_sq f n).symm), ?_⟩
  calc
    (∑' n : ℕ, ‖annihilate f n‖^2) = ∑' n : ℕ, ((n : ℝ)+1)*‖f (n+1)‖^2 :=
      tsum_congr (annihilate_sq f)
    _ = ∑' n : ℕ, (n : ℝ)*‖f n‖^2 := by
      conv_rhs => rw [hN.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_add, Nat.cast_one]

/-- The corresponding exact creation graph norm has the vacuum +1 term.
This is the term retained by the Gowdy m^-3 estimate and the MS arbitrary
occupation creation error in the original analytic source. -/
theorem create_number_graph (f : ℕ → H)
    (h0 : Summable (fun n : ℕ => ‖f n‖^2))
    (hN : Summable (fun n : ℕ => (n : ℝ)*‖f n‖^2)) :
    Summable (fun n : ℕ => ‖create f n‖^2) ∧
      (∑' n : ℕ, ‖create f n‖^2) =
        (∑' n : ℕ, (n : ℝ)*‖f n‖^2) + ∑' n : ℕ, ‖f n‖^2 := by
  have hs : Summable (fun n : ℕ => (n : ℝ)*‖f n‖^2 + ‖f n‖^2) := hN.add h0
  have hsh : Summable (fun n : ℕ => ‖create f (n+1)‖^2) := by
    apply hs.congr
    intro n
    rw [create_sq]
    ring
  have hu : Summable (fun n : ℕ => ‖create f n‖^2) := (summable_nat_add_iff 1).mp hsh
  refine ⟨hu, ?_⟩
  rw [hu.tsum_eq_zero_add]
  simp only [create, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
  calc
    (∑' n : ℕ, ‖create f (n+1)‖^2) = ∑' n : ℕ, ((n : ℝ)+1)*‖f n‖^2 :=
      tsum_congr (create_sq f)
    _ = ∑' n : ℕ, ((n : ℝ)*‖f n‖^2 + ‖f n‖^2) := by
      apply tsum_congr
      intro n
      ring
    _ = _ := hN.tsum_add h0

end NumberGraph

section PairColumn
variable {Y H : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The actual vacuum/two-particle column update of the normalized massive
MS source-family approximation: all other occupation rows are zero. P
is the existing genuine approximate mass map on the source family. -/
noncomputable def pairColumn (ω : ℝ) (P : Y →ₗ[ℝ] Y) (u : Y) : ℕ → Y
  | 0 => u
  | 2 => (-(1/(Real.sqrt 2*ω^2))) • P u
  | _ => 0

/-- Exact physical annihilator L=b+ω^-2 A b†. J identifies the actual
source family with its physical Hilbert image. The mass action is only
linear on this source family; a bounded background mass is not assumed. -/
noncomputable def physicalSquare (ω : ℝ) (J A : Y →ₗ[ℝ] H)
    (F : ℕ → Y) (n : ℕ) : H :=
  J (annihilate F n) + (1/ω^2) • A (create F n)

/-- Cancellation of the one-particle row is precisely the genuine
approximation error A-JP, with no assumption that A and P commute. -/
theorem actual_pair_one_row (ω : ℝ) (J A : Y →ₗ[ℝ] H)
    (P : Y →ₗ[ℝ] Y) (u : Y) (hω : 0 < ω) :
    physicalSquare ω J A (pairColumn ω P u) 1 =
      (1/ω^2) • (A u-J (P u)) := by
  have hs : Real.sqrt (2:ℝ) * (-(1/(Real.sqrt 2*ω^2))) = -(1/ω^2) := by
    field_simp [(Real.sqrt_pos.2 (by norm_num : 0 < (2:ℝ))).ne', hω.ne']
  simp only [physicalSquare, annihilate, create, Nat.cast_one, Nat.cast_zero,
    zero_add, Real.sqrt_one, one_smul, pairColumn, map_smul, smul_smul]
  rw [show (1:ℝ)+1=2 by norm_num, hs]
  rw [neg_smul, smul_sub]
  abel

/-- The three-particle row is the actual residual creation term; its
coefficient is -sqrt(3/2) ω^-4. -/
theorem actual_pair_three_row (ω : ℝ) (J A : Y →ₗ[ℝ] H)
    (P : Y →ₗ[ℝ] Y) (u : Y) (hω : 0 < ω) :
    physicalSquare ω J A (pairColumn ω P u) 3 =
      (-(Real.sqrt 3/Real.sqrt 2)/ω^4) • A (P u) := by
  have hs : (1/ω^2) * (Real.sqrt (3:ℝ) * (-(1/(Real.sqrt 2*ω^2)))) =
      -(Real.sqrt 3/Real.sqrt 2)/ω^4 := by
    field_simp [(Real.sqrt_pos.2 (by norm_num : 0 < (2:ℝ))).ne', hω.ne']
    <;> ring
  simp only [physicalSquare, annihilate, create, pairColumn, smul_zero,
    map_zero, zero_add, map_smul, smul_smul]
  rw [show ((2 : ℕ) : ℝ)+1=3 by norm_num, hs]

/-- Original appended column preserves its exact Hilbert squared norm
as the vacuum norm plus the physical pair-column norm. -/
theorem actual_pair_column_sq_norm (ω : ℝ) (P : Y →ₗ[ℝ] Y)
    (u : Y) (hω : 0 < ω) :
    ‖pairColumn ω P u 0‖^2 + ‖pairColumn ω P u 2‖^2 =
      ‖u‖^2 + (1/(2*ω^4))*‖P u‖^2 := by
  simp only [pairColumn, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
  have hs : (1/(Real.sqrt 2 * ω^2))^2 = 1/(2*ω^4) := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    ring
  rw [hs]

end PairColumn

#print axioms annihilate_number_graph
#print axioms create_number_graph
#print axioms actual_pair_one_row
#print axioms actual_pair_three_row
#print axioms actual_pair_column_sq_norm
end LQG.Phenomenology.HybridFockOccupationRepair
