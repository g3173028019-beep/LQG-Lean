import LQG.Continuum.LightlikeAdjoint
import LQG.Continuum.WindingHaar
/-! The flat torsion point diag(i,-i) of the cell with relator g⁴.
The two-dimensional real obstruction is measured by the off-diagonal su(2)
entry. The same cell has a directly integrated quadratic Haar cutoff.
This is not an assertion of a manifold-wide exponent theorem. -/
noncomputable section
open Matrix Lightlike Lightlike.SU2 Lightlike.SpinFoam
namespace LQG.Continuum.Winding

def quarter : Lightlike.SU2 := torus Complex.I (by simp)
theorem quarter_pow : quarter ^ 4 = 1 := by
  apply Subtype.ext
  change (diagonal ![Complex.I,star Complex.I])^4 = (1 : Matrix (Fin 2) (Fin 2) ℂ)
  rw [diagonal_pow, ← diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp [pow_succ]

def crossEntry : (Unit → su2) →ₗ[ℝ] ℂ where
  toFun v := ((v () : su2) : Matrix (Fin 2) (Fin 2) ℂ) 0 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def tangential (z : ℂ) : su2 :=
  ⟨!![0,z;-star z,0],by
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
    · simp [Matrix.trace, Fin.sum_univ_two]⟩

theorem crossEntry_surj : Function.Surjective crossEntry :=
  fun z => ⟨fun _ => tangential z,by rfl⟩

private theorem adjoint_entries (x : su2) (i j : Fin 2) :
    ((adRep quarter x : su2) : Matrix (Fin 2) (Fin 2) ℂ) i j =
      (if i=j then (1:ℂ) else -1)*(x:Matrix (Fin 2) (Fin 2) ℂ) i j := by
  rw [adRep_coe]
  change ((diagonal ![Complex.I,star Complex.I])*(x:Matrix (Fin 2) (Fin 2) ℂ)*
     star (diagonal ![Complex.I,star Complex.I])) i j = _
  rw [star_eq_conjTranspose,diagonal_conjTranspose, mul_diagonal,diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp [Complex.I_sq]

private theorem lower_of_upper_zero (x : su2)
    (h:(x : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0) :
    (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
  have a := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 1 0) x.2.1
  simpa [Matrix.conjTranspose_apply,h] using a.symm

theorem fixed_iff_entry (x : su2) :
    adRep quarter x = x ↔ (x : Matrix (Fin 2) (Fin 2) ℂ) 0 1=0 := by
  constructor
  · intro h
    have a := adjoint_entries x 0 1
    rw [h] at a
    simp at a
    linear_combination a/2
  · intro h
    apply Subtype.ext
    ext i j
    rw [adjoint_entries]
    fin_cases i <;> fin_cases j <;> simp [h,lower_of_upper_zero x h]

theorem quarter_range :
    LinearMap.range (d1 adRep (complex 4) (fun _ => quarter)) =
      LinearMap.ker crossEntry := by
  ext y
  rw [LinearMap.mem_range,LinearMap.mem_ker]
  change (∃ Φ, d1 adRep (complex 4) (fun _ => quarter) Φ = y) ↔
    ((y () : su2) : Matrix (Fin 2) (Fin 2) ℂ) 0 1=0
  rw [← fixed_iff_entry, ← image_iff_fixed adRep quarter (by decide : 0<4) quarter_pow]
  exact ⟨fun ⟨x,h⟩ => ⟨x,congrFun h ()⟩,fun ⟨x,h⟩ => ⟨x,funext (fun u => by cases u; exact h)⟩⟩

def quarterH2 : H2 adRep (complex 4) (fun _ => quarter) ≃ₗ[ℝ] ℂ := by
  unfold H2
  rw [quarter_range]
  exact crossEntry.quotKerEquivOfSurjective crossEntry_surj

/-- Correlating two *independent* computations on this particular cell. -/
theorem quarter_obstruction_and_growth (r:ℕ) :
    Module.finrank ℝ (H2 adRep (complex 4) (fun _ => quarter))=2 ∧
    windingZ 4 (2*r)=(r:ℝ)^2 := by
  exact ⟨quarterH2.finrank_eq.trans Complex.finrank_real_complex,
    (cutoff_exact 4 (by decide) r).1⟩

#print axioms quarterH2
#print axioms quarter_obstruction_and_growth
end LQG.Continuum.Winding
