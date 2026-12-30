import LQG.Kinematics.ImportedSpinRep
import LQG.Kinematics.SpinAxis
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The actual differential of the symmetric tensor SU(2) representation.
The summands differentiate single tensor factors, not a postulated spin algebra. -/
noncomputable section
namespace LQG.Kinematics.Graph.SpinDiff
open Matrix Finset
open Lightlike.SU2 (Str kron emb spinMat)
abbrev Two := Matrix (Fin 2) (Fin 2) ℂ
abbrev Big (n : ℕ) := Matrix (Str n) (Str n) ℂ
abbrev Small (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℂ
variable {n : ℕ}
def tensor (a : Fin n → Two) : Big n := .of fun s t => ∏ i, a i (s i) (t i)
theorem tensor_mul (a b : Fin n → Two) : tensor a * tensor b = tensor (fun i => a i * b i) := by
  ext s t
  simp only [tensor, Matrix.mul_apply, Matrix.of_apply]
  rw [prod_univ_sum, Fintype.piFinset_univ]
  simp [prod_mul_distrib]

def oneAt (i : Fin n) (a : Two) (j : Fin n) : Two := if j=i then a else 1
def slot (i : Fin n) (a : Two) : Big n := tensor (oneAt i a)
def full (n : ℕ) (a : Two) : Big n := ∑ i, slot i a
def small (n : ℕ) (a : Two) : Small n := (emb n)ᴴ * full n a * emb n

theorem slot_entry (i : Fin n) (a : Two) (s t : Str n) :
    slot i a s t = (∏ j ∈ univ.erase i, (1:Two) (s j) (t j)) * a (s i) (t i) := by
  change (∏ j, oneAt i a j (s j) (t j)) = _
  rw [← prod_erase_mul univ (fun j => oneAt i a j (s j) (t j)) (mem_univ i)]
  congr 1
  · apply prod_congr rfl; intro j hj; simp [oneAt,(mem_erase.mp hj).1]
  · simp [oneAt]

theorem slot_sub (i : Fin n) (a b : Two) : slot i (a-b) = slot i a - slot i b := by
  ext s t; simp [slot_entry,mul_sub]

theorem slot_smul (i : Fin n) (z : ℂ) (a : Two) : slot i (z • a) = z • slot i a := by
  ext s t; simp [slot_entry,mul_left_comm]

theorem slot_mul (i : Fin n) (a b : Two) : slot i a * slot i b = slot i (a*b) := by
  unfold slot; rw [tensor_mul]; congr 1; funext j; by_cases h : j=i <;> simp [oneAt,h]

theorem slot_exchange {i j : Fin n} (h : i≠j) (a b : Two) :
    slot i a * slot j b = slot j b * slot i a := by
  unfold slot; rw [tensor_mul,tensor_mul]; congr 1; funext k
  by_cases p : k=i <;> by_cases q : k=j <;> simp_all [oneAt]

theorem full_sub (n : ℕ) (a b : Two) : full n (a-b) = full n a - full n b := by
  simp [full,slot_sub,sum_sub_distrib]

theorem full_smul (n : ℕ) (z : ℂ) (a : Two) : full n (z • a) = z • full n a := by
  simp [full,slot_smul,smul_sum]

theorem full_bracket (n : ℕ) (a b : Two) :
    full n a * full n b - full n b * full n a = full n (a*b-b*a) := by
  unfold full; rw [sum_mul_sum,sum_mul_sum,sum_comm (f := fun i j => slot i b * slot j a),← sum_sub_distrib]
  apply sum_congr rfl; intro i _
  rw [← sum_sub_distrib, sum_eq_single i]
  · rw [slot_mul,slot_mul,slot_sub]
  · intro j _ h; rw [slot_exchange h.symm,sub_self]
  · simp

theorem kron_tangent {g : ℝ → Two} {a : Two} (h0 : g 0 = 1)
    (h : ∀ i j, HasDerivAt (fun t => g t i j) (a i j) 0) (s t : Str n) :
    HasDerivAt (fun u => kron n (g u) s t) (full n a s t) 0 := by
  simpa only [Lightlike.SU2.kron_apply,full,Matrix.sum_apply,slot_entry,h0,smul_eq_mul] using
    (HasDerivAt.fun_finsetProd (u := univ) (f := fun i u => g u (s i) (t i))
      (f' := fun i => a (s i) (t i)) (fun i _ => h (s i) (t i)))

theorem tan_lmul {I J K : Type*} [Fintype J] {g : ℝ → Matrix J K ℂ} {a : Matrix J K ℂ}
    (h : ∀ i j, HasDerivAt (fun t => g t i j) (a i j) 0) (M : Matrix I J ℂ) (i j) :
    HasDerivAt (fun t => (M * g t) i j) ((M * a) i j) 0 :=
  HasDerivAt.fun_sum fun k _ => (h k j).const_mul (M i k)

theorem tan_rmul {I J K : Type*} [Fintype J] {g : ℝ → Matrix I J ℂ} {a : Matrix I J ℂ}
    (h : ∀ i j, HasDerivAt (fun t => g t i j) (a i j) 0) (M : Matrix J K ℂ) (i j) :
    HasDerivAt (fun t => (g t * M) i j) ((a * M) i j) 0 :=
  HasDerivAt.fun_sum fun k _ => (h i k).mul_const (M k j)

theorem spin_tangent {g : ℝ → Two} {a : Two} (h0 : g 0 = 1)
    (h : ∀ i j, HasDerivAt (fun t => g t i j) (a i j) 0) (i j : Fin (n+1)) :
    HasDerivAt (fun t => spinMat n (g t) i j) (small n a i j) 0 :=
  tan_rmul (tan_lmul (kron_tangent h0 h) _) _ i j

theorem axis_spin_tangent (n : ℕ) (d : SpinAxis.Direction) (i j : Fin (n+1)) :
    HasDerivAt (fun t => spinMat n (SpinAxis.curve d t).val i j)
      (small n (SpinAxis.generator d) i j) 0 :=
  spin_tangent (by rw [SpinAxis.curve_zero]; rfl) (SpinAxis.curve_tangent d) i j

#print axioms full_bracket
#print axioms axis_spin_tangent
end LQG.Kinematics.Graph.SpinDiff
