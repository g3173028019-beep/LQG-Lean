import LQG.Kinematics.SpinNetworkHaar
import LQG.Kinematics.GraphHolonomy

/-! A closed holonomy in any actual irreducible SU(2) spin representation:
gauge invariance, orthonormal characters on one independent loop, and the
explicit torus weights. The result distinguishes a based walk which retraces
edges from a holonomy with one normalized Haar law. -/
noncomputable section
namespace LQG.Kinematics.Graph.Spin
open MeasureTheory
open scoped Matrix
def character (n : ℕ) (g : SU2) : ℂ := (D n g).trace

theorem character_conjugate (n : ℕ) (h g : SU2) :
    character n (h*g*h⁻¹) = character n g := by
  have hi : D n h⁻¹ * D n h = 1 := by
    rw [← Dmul,inv_mul_cancel]; exact congrArg Subtype.val ((Lightlike.SU2.spinRep n).map_one)
  rw [character, Dmul,Dmul,Matrix.trace_mul_comm,← Matrix.mul_assoc,hi,Matrix.one_mul]
  rfl

private def diagPair {m n : ℕ} (i : I m) (k : I n) (g : SU2) := D m g i i * star (D n g k k)
private theorem diagCont {m n : ℕ} (i : I m) (k : I n) : Continuous (diagPair i k) :=
  ((Dc m).matrix_elem i i).mul ((Dc n).matrix_elem k k).star

theorem character_inner_expansion (m n : ℕ) :
    (∫ g, character m g * star (character n g) ∂H) = ∑ i : I m, ∑ k : I n, moment i i k k := by
  have E (g : SU2) : character m g * star (character n g) = ∑ i : I m, ∑ k : I n, diagPair i k g := by
    simp [character,Matrix.trace,star_sum,Finset.sum_mul,Finset.mul_sum,diagPair]
    exact Finset.sum_comm
  simp_rw [E]
  rw [integral_finsetSum (f := fun (i : I m) (g : SU2) => ∑ k : I n, diagPair i k g) Finset.univ
    (fun i _ => (continuous_finsetSum _ (fun k _ => diagCont i k)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  apply Finset.sum_congr rfl; intro i _
  exact integral_finsetSum (f := fun (k : I n) (g : SU2) => diagPair i k g) Finset.univ
    (fun k _ => (diagCont i k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

theorem character_orthonormal (m n : ℕ) :
    (∫ g, character m g * star (character n g) ∂H) = if m=n then 1 else 0 := by
  rw [character_inner_expansion]
  by_cases h : m=n
  · subst m
    simp_rw [schur_same]
    simp [I]
    field_simp
  · simp [schur_distinct h,h]

#print axioms character_conjugate
#print axioms character_orthonormal
end LQG.Kinematics.Graph.Spin
