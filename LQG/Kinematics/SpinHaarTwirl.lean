import LQG.Kinematics.ImportedSpinRep
import LQG.Kinematics.HaarRefinement
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Normalized Haar twirl of the actual symmetric-power representations in
Lightlike. Rectangular matrix integrals are defined entrywise; Haar invariance,
irreducibility, and the ordinary finite trace determine them explicitly. -/
noncomputable section
namespace LQG.Kinematics.Graph.Spin
open MeasureTheory
open scoped Matrix
abbrev I (n : ℕ) := Fin (n+1)
def D (n : ℕ) (u : SU2) : Matrix (I n) (I n) ℂ := (Lightlike.SU2.spinRep n u).val
theorem Dc (n : ℕ) : Continuous (D n) := Lightlike.SU2.continuous_spinRep
theorem Dmul (n : ℕ) (u v : SU2) : D n (u*v) = D n u * D n v :=
  congrArg Subtype.val ((Lightlike.SU2.spinRep n).map_mul u v)
theorem Dstar (n : ℕ) (u : SU2) : (D n u)ᴴ * D n u = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (Lightlike.SU2.spinRep n u).property

def mean {m n : ℕ} (F : SU2 → Matrix (I m) (I n) ℂ) : Matrix (I m) (I n) ℂ :=
  Matrix.of fun i j => ∫ g, F g i j ∂H

private theorem hcint {f : SU2 → ℂ} (h : Continuous f) : Integrable f H :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem mean_left {k m n : ℕ} (A : Matrix (I k) (I m) ℂ)
    {F : SU2 → Matrix (I m) (I n) ℂ} (hF : Continuous F) :
    mean (fun g => A * F g) = A * mean F := by
  ext i j
  change (∫ g, (A * F g) i j ∂H) = _
  simp only [Matrix.mul_apply, mean, Matrix.of_apply]
  rw [integral_finsetSum (f := fun r g => A i r * F g r j) Finset.univ (fun r _ => hcint (continuous_const.mul (hF.matrix_elem r j)))]
  simp only [integral_const_mul]

theorem mean_right {k m n : ℕ} (A : Matrix (I n) (I k) ℂ)
    {F : SU2 → Matrix (I m) (I n) ℂ} (hF : Continuous F) :
    mean (fun g => F g * A) = mean F * A := by
  ext i j
  change (∫ g, (F g * A) i j ∂H) = _
  simp only [Matrix.mul_apply, mean, Matrix.of_apply]
  rw [integral_finsetSum (f := fun r g => F g i r * A r j) Finset.univ (fun r _ => hcint ((hF.matrix_elem i r).mul continuous_const))]
  simp only [integral_mul_const]

def conjugate {m n : ℕ} (A : Matrix (I m) (I n) ℂ) (g : SU2) :=
  D m g * A * (D n g)ᴴ

theorem conjugate_continuous {m n : ℕ} (A : Matrix (I m) (I n) ℂ) :
    Continuous (conjugate A) := ((Dc m).matrix_mul continuous_const).matrix_mul (Dc n).matrix_conjTranspose

def twirl {m n : ℕ} (A : Matrix (I m) (I n) ℂ) := mean (conjugate A)

theorem twirl_commutes {m n : ℕ} (A : Matrix (I m) (I n) ℂ) (h : SU2) :
    D m h * twirl A = twirl A * D n h := by
  have hi : D m h * twirl A * (D n h)ᴴ = twirl A := by
    unfold twirl
    rw [← mean_left _ (conjugate_continuous A),
        ← mean_right _ (continuous_const.matrix_mul (conjugate_continuous A))]
    ext i j
    change (∫ g, (D m h * conjugate A g * (D n h)ᴴ) i j ∂H) = _
    have eq (g : SU2) : D m h * conjugate A g * (D n h)ᴴ = conjugate A (h*g) := by
      simp [conjugate,Dmul,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    simp_rw [eq]
    exact integral_mul_left_eq_self (μ := H) (fun g => conjugate A g i j) h
  simpa only [Matrix.mul_assoc,Dstar,Matrix.mul_one] using congrArg (fun M => M * D n h) hi

def twirlHom {m n : ℕ} (A : Matrix (I m) (I n) ℂ) :
    Representation.IntertwiningMap (Lightlike.SU2.spinRepresentation n) (Lightlike.SU2.spinRepresentation m) where
  toLinearMap := Matrix.mulVecLin (twirl A)
  isIntertwining' g := by
    apply LinearMap.ext
    intro v
    change (twirl A) *ᵥ (D n g *ᵥ v) = D m g *ᵥ ((twirl A) *ᵥ v)
    simp_rw [Matrix.mulVec_mulVec,twirl_commutes]

theorem twirl_off {m n : ℕ} (A : Matrix (I m) (I n) ℂ) (hmn : m ≠ n) : twirl A = 0 := by
  letI := Lightlike.SU2.spinRepresentation_isIrreducible (n := m)
  letI := Lightlike.SU2.spinRepresentation_isIrreducible (n := n)
  rcases Representation.IsIrreducible.bijective_or_eq_zero (twirlHom A) with hb | hz
  · have hh := (LinearEquiv.ofBijective (twirlHom A).toLinearMap hb).finrank_eq
    simp [I] at hh
    exact (hmn hh.symm).elim
  · apply Matrix.mulVecLin_injective
    rw [Matrix.mulVecLin_zero]
    exact congrArg Representation.IntertwiningMap.toLinearMap hz

theorem twirl_scalar {n : ℕ} (A : Matrix (I n) (I n) ℂ) : ∃ z : ℂ, twirl A = z • 1 := by
  letI := Lightlike.SU2.spinRepresentation_isIrreducible (n := n)
  obtain ⟨z,hz⟩ := Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := Lightlike.SU2.spinRepresentation n) |>.surjective (twirlHom A)
  refine ⟨z, Matrix.mulVecLin_injective ?_⟩
  have hx := congrArg Representation.IntertwiningMap.toLinearMap hz.symm
  rw [Algebra.algebraMap_eq_smul_one] at hx
  change (twirl A).mulVecLin = z • LinearMap.id at hx
  simpa using hx

theorem trace_twirl {n : ℕ} (A : Matrix (I n) (I n) ℂ) : (twirl A).trace = A.trace := by
  calc
    _ = ∫ g, (conjugate A g).trace ∂H := by
      simp only [twirl, mean, Matrix.trace,Matrix.diag,Matrix.of_apply]
      exact (integral_finsetSum _ (fun r _ => hcint ((conjugate_continuous A).matrix_elem r r))).symm
    _ = ∫ _g : SU2, A.trace ∂H := by
      congr 1; funext g
      rw [conjugate,Matrix.trace_mul_comm,← Matrix.mul_assoc,Dstar,Matrix.one_mul]
    _ = _ := by simp

theorem twirl_diagonal {n : ℕ} (A : Matrix (I n) (I n) ℂ) :
    twirl A = (A.trace / (n+1 : ℂ)) • 1 := by
  obtain ⟨z,hz⟩ := twirl_scalar A
  have ht := trace_twirl A
  rw [hz,Matrix.trace_smul,Matrix.trace_one] at ht
  have hz' : z * (n + 1 : ℂ) = A.trace := by simpa [I] using ht
  rw [hz, ← hz']
  have hn : (n+1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [mul_div_cancel_right₀ _ hn]

#print axioms twirl_off
#print axioms twirl_diagonal
end LQG.Kinematics.Graph.Spin
