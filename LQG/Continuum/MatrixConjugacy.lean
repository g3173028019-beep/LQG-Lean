import LQG.Kinematics.ImportedSpinRep
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
/- Copyright 2026 The Lightlike contributors; Apache-2.0. See Lightlike-LICENSE.txt.
Targeted port from SU2Conjugacy.lean (blob 8b1fce52cfc34fb6b81b886d4fda7a7dac02bf20)
and WeylIntegrationSU2.lean (blob 9850ac500a6b389ace0c797f32faa37a83e75210) at
0c175f53243fd23cbe8549394c2bfb45fe0f1913. Rewired torusExp to the v0.3.0 symmetric
power representation already in the project; no Spin4 superlibrary import. -/
open Matrix

namespace LQG.Continuum.MatrixClass
open Lightlike

noncomputable section

/-- For `g ∈ SU(2)` the conjugate transpose is the adjugate. -/
lemma su2_star_eq_adjugate (g : SU2) :
    star (g : Matrix (Fin 2) (Fin 2) ℂ) = adjugate (g : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨hU, hdet⟩ := mem_specialUnitaryGroup_iff.mp g.2
  have hstar : star (g : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    mem_unitaryGroup_iff'.mp hU
  calc star (g : Matrix (Fin 2) (Fin 2) ℂ)
      = star (g : Matrix (Fin 2) (Fin 2) ℂ) *
          ((g : Matrix (Fin 2) (Fin 2) ℂ) * adjugate (g : Matrix (Fin 2) (Fin 2) ℂ)) := by
        rw [mul_adjugate, hdet, one_smul, mul_one]
    _ = adjugate (g : Matrix (Fin 2) (Fin 2) ℂ) := by rw [← Matrix.mul_assoc, hstar, Matrix.one_mul]

/-- The lower right entry of `g ∈ SU(2)` is the conjugate of the upper left one. -/
lemma su2_apply_one_one (g : SU2) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = starRingEnd ℂ ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) := by
  have e00 := congrFun (congrFun (su2_star_eq_adjugate g) 0) 0
  simp only [adjugate_fin_two, star_apply, of_apply, cons_val', cons_val_zero, cons_val_one,
    empty_val', cons_val_fin_one] at e00
  exact e00.symm

/-- The lower left entry of `g ∈ SU(2)` is minus the conjugate of the upper right one. -/
lemma su2_apply_one_zero (g : SU2) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -starRingEnd ℂ ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) := by
  have e01 := congrFun (congrFun (su2_star_eq_adjugate g) 0) 1
  simp only [adjugate_fin_two, star_apply, of_apply, cons_val', cons_val_zero, cons_val_one,
    empty_val', cons_val_fin_one] at e01
  have h : starRingEnd ℂ (starRingEnd ℂ ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0)) =
      starRingEnd ℂ (-(g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) := congrArg (starRingEnd ℂ) e01
  rw [Complex.conj_conj, map_neg] at h
  exact h

/-- The element `[[a, -b̄], [b, ā]]` of SU(2) with first column the unit vector `(a, b)`. -/
def su2OfColumn (a b : ℂ) (h : a * starRingEnd ℂ a + b * starRingEnd ℂ b = 1) : SU2 :=
  ⟨!![a, -starRingEnd ℂ b; b, starRingEnd ℂ a], by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · have hs : star (!![a, -starRingEnd ℂ b; b, starRingEnd ℂ a] : Matrix (Fin 2) (Fin 2) ℂ) =
          !![starRingEnd ℂ a, starRingEnd ℂ b; -b, a] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
      rw [hs, Matrix.mul_fin_two, Matrix.one_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;>
        first
          | linear_combination h
          | ring
    · rw [det_fin_two_of]
      linear_combination h⟩

lemma su2OfColumn_coe (a b : ℂ) (h : a * starRingEnd ℂ a + b * starRingEnd ℂ b = 1) :
    (su2OfColumn a b h : Matrix (Fin 2) (Fin 2) ℂ) = !![a, -starRingEnd ℂ b; b, starRingEnd ℂ a] := rfl

/-- **Every element of SU(2) is conjugate to a diagonal element.** -/
theorem exists_conj_torus (g : SU2) :
    ∃ (h : SU2) (z : ℂ) (hz : z * star z = 1), g = h * SU2.torus z hz * h⁻¹ := by
  -- an eigenvector
  obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue
    (Matrix.toLin' (g : Matrix (Fin 2) (Fin 2) ℂ))
  obtain ⟨v, hv⟩ := hlam.exists_hasEigenvector
  have hGv : (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v = lam • v := hv.apply_eq_smul
  have hv0 : v ≠ 0 := hv.2
  have e0 : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * v 0 + (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * v 1 =
      lam * v 0 := by
    have h := congrFun hGv 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  have e1 : -starRingEnd ℂ ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) * v 0 +
      starRingEnd ℂ ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) * v 1 = lam * v 1 := by
    have h := congrFun hGv 1
    rw [← su2_apply_one_zero g, ← su2_apply_one_one g]
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  -- normalise it
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Complex.normSq (v 0) + Complex.normSq (v 1) := ⟨_, rfl⟩
  have hNpos : 0 < N := by
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hv0 (funext fun i => by fin_cases i <;> simp [hcon.1, hcon.2])
    have h0 := Complex.normSq_nonneg (v 0)
    have h1 := Complex.normSq_nonneg (v 1)
    rcases hne with h | h
    · have := Complex.normSq_pos.2 h
      linarith
    · have := Complex.normSq_pos.2 h
      linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt N := ⟨_, rfl⟩
  have hrpos : 0 < r := by rw [hr]; exact Real.sqrt_pos.2 hNpos
  have hrne : (r : ℂ) ≠ 0 := by exact_mod_cast hrpos.ne'
  have hr2 : (r : ℂ) * (r : ℂ) = (N : ℂ) := by
    rw [← Complex.ofReal_mul, hr, Real.mul_self_sqrt hNpos.le]
  have hsum : v 0 * starRingEnd ℂ (v 0) + v 1 * starRingEnd ℂ (v 1) = (N : ℂ) := by
    rw [Complex.mul_conj, Complex.mul_conj, hN, Complex.ofReal_add]
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = v 0 / r := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℂ, b = v 1 / r := ⟨_, rfl⟩
  have hab : a * starRingEnd ℂ a + b * starRingEnd ℂ b = 1 := by
    have h1 : a * starRingEnd ℂ a + b * starRingEnd ℂ b =
        (v 0 * starRingEnd ℂ (v 0) + v 1 * starRingEnd ℂ (v 1)) / ((r : ℂ) * (r : ℂ)) := by
      rw [ha, hb]
      simp only [map_div₀, Complex.conj_ofReal]
      field_simp
    rw [h1, hsum, hr2, div_self]
    exact_mod_cast hNpos.ne'
  have ea0 : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * a + (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * b =
      lam * a := by
    rw [ha, hb]
    linear_combination e0 / (r : ℂ)
  have ea1 : -starRingEnd ℂ ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) * a +
      starRingEnd ℂ ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) * b = lam * b := by
    rw [ha, hb]
    linear_combination e1 / (r : ℂ)
  have c0 : starRingEnd ℂ ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) * starRingEnd ℂ a +
      starRingEnd ℂ ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) * starRingEnd ℂ b =
      starRingEnd ℂ lam * starRingEnd ℂ a := by
    have h := congrArg (starRingEnd ℂ) ea0
    simpa only [map_add, map_mul] using h
  have c1 : -(g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * starRingEnd ℂ a +
      (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * starRingEnd ℂ b = starRingEnd ℂ lam * starRingEnd ℂ b := by
    have h := congrArg (starRingEnd ℂ) ea1
    simpa only [map_add, map_mul, map_neg, Complex.conj_conj] using h
  -- the conjugating element
  have hg : (g : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(g : Matrix (Fin 2) (Fin 2) ℂ) 0 0, (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1;
        -starRingEnd ℂ ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1),
        starRingEnd ℂ ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [su2_apply_one_zero g, su2_apply_one_one g]
  have hdiag : (diagonal ![lam, star lam] : Matrix (Fin 2) (Fin 2) ℂ) =
      !![lam, 0; 0, starRingEnd ℂ lam] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hprod : (g : Matrix (Fin 2) (Fin 2) ℂ) * (su2OfColumn a b hab : Matrix (Fin 2) (Fin 2) ℂ) =
      (su2OfColumn a b hab : Matrix (Fin 2) (Fin 2) ℂ) * diagonal ![lam, star lam] := by
    rw [hdiag, su2OfColumn_coe]
    nth_rewrite 1 [hg]
    rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;>
      first
        | linear_combination ea0
        | linear_combination ea1
        | linear_combination c0
        | linear_combination (-1 : ℂ) * c1
  have hk : ((su2OfColumn a b hab)⁻¹ * g * su2OfColumn a b hab : SU2).1 = diagonal ![lam, star lam] := by
    show ((su2OfColumn a b hab)⁻¹ : SU2).1 * (g : Matrix (Fin 2) (Fin 2) ℂ) *
      (su2OfColumn a b hab : Matrix (Fin 2) (Fin 2) ℂ) = _
    rw [Matrix.mul_assoc, hprod, ← Matrix.mul_assoc]
    have hinv : ((su2OfColumn a b hab)⁻¹ : SU2).1 * (su2OfColumn a b hab : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
      congrArg Subtype.val (inv_mul_cancel (su2OfColumn a b hab))
    rw [hinv, Matrix.one_mul]
  have hz : lam * star lam = 1 := by
    have hU := mem_unitaryGroup_iff.1
      (mem_specialUnitaryGroup_iff.1 ((su2OfColumn a b hab)⁻¹ * g * su2OfColumn a b hab : SU2).2).1
    rw [hk] at hU
    have h00 := congrFun (congrFun hU 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.diagonal_apply] using h00
  refine ⟨su2OfColumn a b hab, lam, hz, ?_⟩
  have hkt : (su2OfColumn a b hab)⁻¹ * g * su2OfColumn a b hab = SU2.torus lam hz := Subtype.ext hk
  rw [← hkt]
  group

def torusExp (θ:ℝ) : SU2 := SU2.torus (Complex.exp (θ * Complex.I)) (by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; simp [Complex.conj_ofReal])

/-- The half-trace `½ tr g = Re g₀₀` of `g ∈ SU(2)`. -/
def su2HalfTr (g : SU2) : ℝ := ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re

lemma su2_trace (g : SU2) :
    (g : Matrix (Fin 2) (Fin 2) ℂ).trace = ((2 * su2HalfTr g : ℝ) : ℂ) := by
  rw [Matrix.trace_fin_two, su2_apply_one_one g, Complex.add_conj]
  rfl

lemma su2HalfTr_conj (h g : SU2) : su2HalfTr (h * g * h⁻¹) = su2HalfTr g := by
  have h1 : ((h * g * h⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ).trace =
      (g : Matrix (Fin 2) (Fin 2) ℂ).trace := by
    show ((h : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ) *
      ((h⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ)).trace = _
    rw [Matrix.trace_mul_cycle]
    have hinv : ((h⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) * (h : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
      congrArg Subtype.val (inv_mul_cancel h)
    rw [hinv, Matrix.one_mul]
  rw [su2_trace, su2_trace] at h1
  have h2 : (2 * su2HalfTr (h * g * h⁻¹) : ℝ) = 2 * su2HalfTr g := by exact_mod_cast h1
  linarith

lemma su2HalfTr_torusExp (θ : ℝ) : su2HalfTr (torusExp θ) = Real.cos θ := by
  show ((diagonal ![Complex.exp (θ * Complex.I), star (Complex.exp (θ * Complex.I))] :
    Matrix (Fin 2) (Fin 2) ℂ) 0 0).re = _
  simp [Complex.exp_ofReal_mul_I_re]

lemma continuous_su2HalfTr : Continuous su2HalfTr :=
  Complex.continuous_re.comp
    ((continuous_apply 0).comp ((continuous_apply 0).comp continuous_subtype_val))

lemma continuous_torusExp : Continuous torusExp := by
  refine continuous_induced_rng.2 ?_
  show Continuous fun θ : ℝ => (diagonal ![Complex.exp (θ * Complex.I),
    star (Complex.exp (θ * Complex.I))] : Matrix (Fin 2) (Fin 2) ℂ)
  refine Continuous.matrix_diagonal (continuous_pi fun i => ?_)
  fin_cases i
  · show Continuous fun θ : ℝ => Complex.exp (θ * Complex.I)
    fun_prop
  · show Continuous fun θ : ℝ => star (Complex.exp (θ * Complex.I))
    exact continuous_star.comp (by fun_prop)

/-! ### Conjugacy classes: angles in `[0, π]` -/

lemma torus_eq_torusExp_arg (z : ℂ) (hz : z * star z = 1) :
    SU2.torus z hz = torusExp (Complex.arg z) := by
  have hn : Complex.normSq z = 1 := by
    have h1 := hz
    rw [Complex.star_def, Complex.mul_conj] at h1
    exact_mod_cast h1
  have hnorm : ‖z‖ = 1 := by
    have h2 : ‖z‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq]; exact hn
    rw [← Real.sqrt_sq (norm_nonneg z), h2, Real.sqrt_one]
  have hzeq : z = Complex.exp ((Complex.arg z : ℝ) * Complex.I) := by
    have h3 := Complex.norm_mul_exp_arg_mul_I z
    rw [hnorm, Complex.ofReal_one, one_mul] at h3
    exact h3.symm
  apply Subtype.ext
  show diagonal ![z, star z] = diagonal ![Complex.exp ((Complex.arg z : ℝ) * Complex.I),
    star (Complex.exp ((Complex.arg z : ℝ) * Complex.I))]
  rw [← hzeq]

lemma torus_swap (z : ℂ) (hz : z * star z = 1) (hz' : star z * star (star z) = 1) :
    SU2.torus z hz =
      su2OfColumn 0 1 (by simp) * SU2.torus (star z) hz' * (su2OfColumn 0 1 (by simp))⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  apply Subtype.ext
  show (diagonal ![z, star z] : Matrix (Fin 2) (Fin 2) ℂ) *
      !![(0 : ℂ), -starRingEnd ℂ 1; 1, starRingEnd ℂ 0] =
    !![(0 : ℂ), -starRingEnd ℂ 1; 1, starRingEnd ℂ 0] * diagonal ![star z, star (star z)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]

/-- Every element of SU(2) is conjugate to `diag(e^{iθ}, e^{-iθ})` with `θ ∈ [0, π]`. -/
theorem exists_conj_torusExp_Icc (g : SU2) :
    ∃ (h : SU2) (θ : ℝ), 0 ≤ θ ∧ θ ≤ Real.pi ∧ g = h * torusExp θ * h⁻¹ := by
  obtain ⟨h, z, hz, hg⟩ := exists_conj_torus g
  by_cases him : 0 ≤ z.im
  · exact ⟨h, Complex.arg z, Complex.arg_nonneg_iff.2 him, Complex.arg_le_pi z, by
      rw [hg, torus_eq_torusExp_arg]⟩
  · have hz' : star z * star (star z) = 1 := by rw [star_star, mul_comm]; exact hz
    have him' : 0 ≤ (star z).im := by
      rw [Complex.star_def, Complex.conj_im]
      linarith [not_le.1 him]
    refine ⟨h * su2OfColumn 0 1 (by simp), Complex.arg (star z), Complex.arg_nonneg_iff.2 him',
      Complex.arg_le_pi _, ?_⟩
    rw [hg, torus_swap z hz hz', torus_eq_torusExp_arg]
    group

lemma su2HalfTr_mem_Icc (g : SU2) : su2HalfTr g ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨h, θ, -, -, rfl⟩ := exists_conj_torusExp_Icc g
  rw [su2HalfTr_conj, su2HalfTr_torusExp]
  exact ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩

/-- **A class function on SU(2) is a function of the half-trace.** -/
theorem su2_eq_of_isClassFunction {α : Type*} (f : SU2 → α) (hcl : ∀ h g : SU2, f (h * g * h⁻¹) = f g)
    (g : SU2) : f g = f (torusExp (Real.arccos (su2HalfTr g))) := by
  obtain ⟨h, θ, h0, hπ, rfl⟩ := exists_conj_torusExp_Icc g
  rw [hcl, su2HalfTr_conj, su2HalfTr_torusExp, Real.arccos_cos h0 hπ]

#print axioms exists_conj_torusExp_Icc
#print axioms su2_eq_of_isClassFunction
end
end LQG.Continuum.MatrixClass
