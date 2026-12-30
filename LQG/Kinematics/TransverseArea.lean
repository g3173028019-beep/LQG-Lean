import LQG.Kinematics.PhysicalSpinCasimir
import LQG.Kinematics.FluxSpectralClosure
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order

/-! Positive area for distinct transverse punctures away from vertices, via
the spectral square root of the true flux Casimir. The dimensionful factor
8πγℓP² is separated from the geometry; no statement about tangent or
multiple edges meeting the surface at a vertex is smuggled into this model. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace LQG.Kinematics.Graph.Spin.Area
open Matrix Finset SpinDiff PW
open scoped MatrixOrder ComplexOrder InnerProductSpace
def rad (n : ℕ) : ℝ := (n:ℝ)/2*((n:ℝ)/2+1)
theorem rad_nn (n : ℕ) : 0 ≤ rad n := by unfold rad; positivity
theorem cas_real (n : ℕ) : casimir n = (rad n : ℂ) • (1 : Small n) := by
  simpa [rad] using casimir_from_rotations n
theorem herm (n : ℕ) : (casimir n).IsHermitian := by
  rw [cas_real]; change _ᴴ = _
  simp [Matrix.conjTranspose_smul]
def magnitude (n : ℕ) : Small n := cfc Real.sqrt (casimir n)

theorem real_scalar (n : ℕ) (r : ℝ) : algebraMap ℝ (Small n) r = (r:ℂ) • (1:Small n) := by
  rw [Algebra.algebraMap_eq_smul_one,RCLike.real_smul_eq_coe_smul (K := ℂ)]; rfl

theorem puncture_sqrt (n : ℕ) : magnitude n = (Real.sqrt (rad n):ℂ) • (1 : Small n) := by
  rw [magnitude,cas_real,← real_scalar,← real_scalar,cfc_algebraMap]

theorem magnitude_positive (n : ℕ) : 0 ≤ magnitude n :=
  cfc_nonneg (fun x _ => Real.sqrt_nonneg x)

theorem magnitude_square (n : ℕ) : magnitude n * magnitude n = casimir n := by
  rw [puncture_sqrt,cas_real,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  simp only [Matrix.one_mul,← Complex.ofReal_mul,Real.mul_self_sqrt (rad_nn n)]

variable {E : Type*} [Fintype E]
def weight (p : Finset E) (s : E → Label) : ℝ := ∑ e ∈ p, Real.sqrt (rad (s e).twiceJ)
def observable (p : Finset E) (k : ℝ) :=
  LQG.Kinematics.Diagonal.op (basis E) (fun s => k * weight p s)
theorem selfAdjoint (p : Finset E) (k : ℝ) : IsSelfAdjoint (observable p k) :=
  LQG.Kinematics.Diagonal.selfAdjoint _ _
theorem mode_spectrum (p : Finset E) (k : ℝ) (s : E → Label) :
    ∃ h : state E s ∈ (observable p k).domain,
      observable p k ⟨state E s,h⟩ = ((k * weight p s : ℝ):ℂ) • state E s := by
  have hm := LQG.Kinematics.Diagonal.mode_mem (basis E) (fun s => k*weight p s) s
  have he := LQG.Kinematics.Diagonal.mode_eval (basis E) (fun s => k*weight p s) s
  simpa only [basis_apply,observable] using (show ∃ h, LQG.Kinematics.Diagonal.op (basis E)
    (fun s => k*weight p s) ⟨basis E s,h⟩ = ((k*weight p s:ℝ):ℂ) • basis E s from ⟨hm,he⟩)

theorem nonzero_gap {n : ℕ} (hn : n≠0) : Real.sqrt 3 / 2 ≤ Real.sqrt (rad n) := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hr : 3/4 ≤ rad n := by unfold rad; nlinarith [mul_nonneg (sub_nonneg.mpr h) (by positivity : 0 ≤ (n:ℝ)+3)]
  have sr := Real.sqrt_le_sqrt hr
  rwa [Real.sqrt_div (by norm_num),show Real.sqrt 4=2 by norm_num] at sr

theorem gap (p : Finset E) (s : E → Label) :
    weight p s = 0 ∨ Real.sqrt 3 / 2 ≤ weight p s := by
  classical
  by_cases h : ∀ e∈p, (s e).twiceJ=0
  · left; unfold weight; apply sum_eq_zero
    intro e he; simp [h e he,rad]
  · push_neg at h; obtain ⟨e,he,hn⟩ := h
    exact Or.inr ((nonzero_gap hn).trans (single_le_sum (f := fun e => Real.sqrt (rad (s e).twiceJ))
      (fun i _ => Real.sqrt_nonneg _) he))

def halfLabel : Label := ⟨1,0,0⟩
theorem single_half_saturates (e : E) :
    weight {e} (fun _ => halfLabel) = Real.sqrt 3 / 2 := by
  simp only [weight,sum_singleton,halfLabel,rad,Nat.cast_one]
  rw [show (1:ℝ)/2*(1/2+1)=3/4 by norm_num, Real.sqrt_div (by norm_num),show Real.sqrt 4=2 by norm_num]

#print axioms puncture_sqrt
#print axioms magnitude_positive
#print axioms mode_spectrum
#print axioms gap
#print axioms single_half_saturates
end LQG.Kinematics.Graph.Spin.Area
