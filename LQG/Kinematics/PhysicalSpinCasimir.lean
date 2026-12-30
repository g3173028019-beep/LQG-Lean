import LQG.Kinematics.SpinSlotFierz

/-! Casimir of the three real group-derived angular momenta. On the full
tensor product a two-slot contribution has an exchange term. On Symⁿ each
unequal-slot pair contributes 1/4 and each equal one 3/4, giving j(j+1). -/
noncomputable section
namespace LQG.Kinematics.Graph.SpinDiff
open Matrix Finset
open Lightlike.SU2 (Str emb)
variable {n : ℕ}

theorem slot_add (i : Fin n) (a b : Two) : slot i (a+b)=slot i a+slot i b := by
  ext s t; simp [slot_entry,mul_add]
theorem slot_one (i : Fin n) : slot i (1:Two) = 1 := by
  have eq : oneAt i (1:Two) = fun _ => 1 := by funext j; simp [oneAt]
  simp only [slot,eq]
  exact Lightlike.SU2.kron_one

theorem fundamental_C : half .x*half .x+half .y*half .y+half .z*half .z = (3/4:ℂ) • (1:Two) := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [half,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,Complex.mul_re,Complex.mul_im,
      Complex.div_re,Complex.div_im,Complex.normSq_apply]

theorem equal_slot (i : Fin n) : dotted i i = (3/4:ℂ) • (1 : Big n) := by
  simp only [dotted,slot_mul,← slot_add,fundamental_C,slot_smul,slot_one]

def cPair (i j : Fin n) : ℂ := 1/4 + if i=j then 1/2 else 0
theorem pair_acts (i j : Fin n) : dotted i j * emb n = cPair i j • emb n := by
  by_cases h : i=j
  · subst j; rw [equal_slot,Matrix.smul_mul,Matrix.one_mul]
    norm_num [cPair]
  · simpa [cPair,h] using exchange_symmetric h

def casimir (n : ℕ) : Small n := J n .x * J n .x + J n .y * J n .y + J n .z * J n .z

theorem casimir_from_rotations (n : ℕ) :
    casimir n = (((n:ℂ)/2)*((n:ℂ)/2+1)) • (1 : Small n) := by
  have expand : ∑ i : Fin n, ∑ j : Fin n, dotted i j = full n (half .x)*full n (half .x) +
      full n (half .y)*full n (half .y) + full n (half .z)*full n (half .z) := by
    simp [full,dotted,Finset.sum_mul_sum,Finset.sum_add_distrib]
  calc
    _ = (emb n)ᴴ * (∑ i : Fin n, ∑ j : Fin n, dotted i j) * emb n := by
      simp only [expand,casimir,J,product_compress,Matrix.mul_add,Matrix.add_mul]
    _ = (emb n)ᴴ * (∑ i : Fin n, ∑ j : Fin n, dotted i j * emb n) := by
      simp only [Matrix.mul_assoc,Matrix.sum_mul]
    _ = (∑ i : Fin n, ∑ j : Fin n, cPair i j) • (1 : Small n) := by
      simp_rw [pair_acts,← Finset.sum_smul,Matrix.mul_smul,Lightlike.SU2.emb_conjTranspose_mul_emb]
    _ = _ := by
      congr 1
      simp [cPair,Finset.sum_add_distrib]
      ring

#print axioms casimir_from_rotations
end LQG.Kinematics.Graph.SpinDiff
