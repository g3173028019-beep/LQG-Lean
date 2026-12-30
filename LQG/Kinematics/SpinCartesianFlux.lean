import LQG.Kinematics.SpinTensorDifferential

/-! Compression preserves the infinitesimal bracket because the symmetric
subspace is invariant. This connects the three actual one-parameter rotations
to Hermitian angular momenta for every nonnegative half-integral spin. -/
noncomputable section
namespace LQG.Kinematics.Graph.SpinDiff
open Matrix Finset
open Lightlike.SU2 (Str kron emb spinMat)
variable {n : ℕ}

theorem full_intertwine (n : ℕ) (a : Two) : full n a * emb n = emb n * small n a := by
  let g (t : ℝ) : Two := 1 + (t : ℂ) • a
  have h0 : g 0 = 1 := by simp [g]
  have h (i j) : HasDerivAt (fun t => g t i j) (a i j) 0 := by
    simpa [g] using (((hasDerivAt_id (0:ℝ)).ofReal_comp.mul_const (a i j)).const_add ((1:Two) i j))
  ext i j
  have h1 := tan_rmul (kron_tangent h0 h) (emb n) i j
  have h2 := tan_lmul (spin_tangent h0 h) (emb n) i j
  simp_rw [Lightlike.SU2.kron_mul_emb] at h1
  exact h1.unique h2

theorem product_compress (n : ℕ) (a b : Two) :
    small n a * small n b = (emb n)ᴴ * (full n a * full n b) * emb n := by
  change (emb n)ᴴ * full n a * emb n * small n b = _
  rw [Matrix.mul_assoc _ (emb n),← full_intertwine]
  simp only [Matrix.mul_assoc]

theorem small_bracket (n : ℕ) (a b : Two) :
    small n a * small n b - small n b * small n a = small n (a*b-b*a) := by
  rw [product_compress,product_compress,small,← full_bracket, Matrix.mul_sub,Matrix.sub_mul]

theorem small_smul (n : ℕ) (z : ℂ) (a : Two) : small n (z • a) = z • small n a := by
  rw [small,full_smul,Matrix.mul_smul,Matrix.smul_mul]; rfl

theorem slot_star (i : Fin n) (a : Two) : (slot i a)ᴴ = slot i aᴴ := by
  ext s t
  change star (∏ j, oneAt i a j (t j) (s j)) = ∏ j, oneAt i aᴴ j (s j) (t j)
  rw [star_prod]; apply prod_congr rfl; intro j _
  by_cases hj : j=i
  · simp [oneAt,hj]
  · simp [oneAt,hj, Matrix.one_apply,eq_comm]

theorem small_star (n : ℕ) (a : Two) : (small n a)ᴴ = small n aᴴ := by
  simp [small,full,Matrix.conjTranspose_sum,slot_star,Matrix.mul_assoc]

inductive Cartesian | x | y | z
open Cartesian
/-- These selectors use the quaternion coordinates of SpinAxis; Cartesian
x,y correspond to the imaginary and real parts, respectively, of its upper
off-diagonal entry. -/
def direction : Cartesian → SpinAxis.Direction
  | .x => ⟨0,1,0,by norm_num⟩
  | .y => ⟨1,0,0,by norm_num⟩
  | .z => ⟨0,0,1,by norm_num⟩
def half : Cartesian → Two
  | .x => !![0,1/2;1/2,0]
  | .y => !![0,-Complex.I/2;Complex.I/2,0]
  | .z => !![1/2,0;0,-1/2]
def J (n : ℕ) (c : Cartesian) := small n (half c)

theorem generator_eq (c : Cartesian) : SpinAxis.generator (direction c) = Complex.I • half c := by
  ext i j; cases c <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [SpinAxis.generator,SpinAxis.pairMat,direction,half,Complex.mul_re,Complex.mul_im,
      Complex.div_re,Complex.div_im,Complex.normSq_apply]

theorem J_hermitian (n : ℕ) (c : Cartesian) : (J n c)ᴴ = J n c := by
  unfold J; rw [small_star]; congr 1
  ext i j; cases c <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [half,Complex.div_re,Complex.div_im,Complex.normSq_apply]

theorem spin_rotation_derivative (n : ℕ) (c : Cartesian) (i j : Fin (n+1)) :
    HasDerivAt (fun t => spinMat n (SpinAxis.curve (direction c) t).val i j)
      ((Complex.I • J n c) i j) 0 := by
  simpa only [generator_eq,small_smul,J] using axis_spin_tangent n (direction c) i j

private theorem half_cycle (a b c : Cartesian)
    (h : (a=.x ∧ b=.y ∧ c=.z) ∨ (a=.y ∧ b=.z ∧ c=.x) ∨ (a=.z ∧ b=.x ∧ c=.y)) :
    half a * half b - half b * half a = Complex.I • half c := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [half,Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im,
        Complex.div_re,Complex.div_im,Complex.normSq_apply]

theorem J_cycle (n : ℕ) (a b c : Cartesian)
    (h : (a=.x ∧ b=.y ∧ c=.z) ∨ (a=.y ∧ b=.z ∧ c=.x) ∨ (a=.z ∧ b=.x ∧ c=.y)) :
    J n a * J n b - J n b * J n a = Complex.I • J n c := by
  unfold J; rw [small_bracket,half_cycle a b c h,small_smul]

#print axioms full_intertwine
#print axioms small_bracket
#print axioms spin_rotation_derivative
#print axioms J_hermitian
#print axioms J_cycle
end LQG.Kinematics.Graph.SpinDiff
