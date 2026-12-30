import LQG.Phenomenology.GowdyOriginalFockNumberRepair
import LQG.Phenomenology.GowdyFockReindexRepair
open scoped BigOperators ENNReal
open Set
namespace LQG.Phenomenology.GowdyOriginalFockRepair
set_option maxHeartbeats 350000
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
/-- Adding one particle in mode m identifies arbitrary occupation multisets
with exactly those containing at least one such particle. This gives the
original oscillator weight reindexing on the full, unrestricted Fock
occupation set. -/
def addParticleEquiv (m : Mode) : Occ ≃ {q : Occ // m ∈ q} where
  toFun q := ⟨m ::ₘ q, Multiset.mem_cons_self _ _⟩
  invFun q := q.1.erase m
  left_inv q := Multiset.erase_cons_head m q
  right_inv q := Subtype.ext (Multiset.cons_erase q.2)

/-- Original normalized annihilation and creation coefficient maps (rows).
They are functions on every occupation, not cutoff matrices. -/
noncomputable def annihilate (m : Mode) (f : Fock) (q : Occ) : ℂ :=
  Real.sqrt ((q.count m : ℝ)+1) • normalized f (m ::ₘ q)
noncomputable def create (m : Mode) (f : Fock) (q : Occ) : ℂ :=
  if m ∈ q then Real.sqrt (q.count m : ℝ) • normalized f (q.erase m) else 0

lemma annihilate_row_sq (m : Mode) (f : Fock) (q : Occ) :
    ‖annihilate m f q‖^2 = numberTerm f m (m ::ₘ q) := by
  rw [annihilate, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (by positivity), numberTerm, Multiset.count_cons_self, Nat.cast_add,
    Nat.cast_one]
lemma create_row_sq_occupied (m : Mode) (f : Fock) (q : Occ) :
    ‖create m f (m ::ₘ q)‖^2 =
      numberTerm f m q + ‖normalized f q‖^2 := by
  rw [create, if_pos (Multiset.mem_cons_self _ _), Multiset.erase_cons_head,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (by positivity), Multiset.count_cons_self, Nat.cast_add, Nat.cast_one,
    numberTerm]
  ring
lemma create_row_zero (m : Mode) (f : Fock) (q : Occ) (h : m ∉ q) : create m f q = 0 :=
  if_neg h



#print axioms annihilate_row_sq
#print axioms create_row_sq_occupied
end LQG.Phenomenology.GowdyOriginalFockRepair
