import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace LQG.Geometry.SpinCasimir
noncomputable section
abbrev Ket := ℕ → ℕ → ℂ
/-- Coefficients in the unnormalised monomial basis x^a y^b. -/
def Jp (v : Ket) : Ket
  | 0, _ => 0
  | a+1, b => (b+1 : ℂ) * v a (b+1)
def Jm (v : Ket) : Ket
  | _, 0 => 0
  | a, b+1 => (a+1 : ℂ) * v (a+1) b
def Jz (v : Ket) : Ket := fun a b => ((a : ℂ)-b)/2 * v a b
def casimir (v : Ket) : Ket := fun a b => Jz (Jz v) a b + (Jp (Jm v) a b + Jm (Jp v) a b)/2

theorem ladder_bracket (v : Ket) (a b : ℕ) : Jp (Jm v) a b - Jm (Jp v) a b = 2 * Jz v a b := by
  cases a <;> cases b <;> simp [Jm,Jp,Jz,Nat.cast_succ] <;> ring

theorem z_plus_bracket (v : Ket) (a b : ℕ) : Jz (Jp v) a b - Jp (Jz v) a b = Jp v a b := by
  cases a <;> simp [Jp,Jz,Nat.cast_succ] <;> ring

theorem z_minus_bracket (v : Ket) (a b : ℕ) : Jz (Jm v) a b - Jm (Jz v) a b = -Jm v a b := by
  cases b <;> simp [Jm,Jz,Nat.cast_succ] <;> ring

theorem spectrum_at (v : Ket) (a b : ℕ) : casimir v a b = (((a : ℂ)+b)/2) * (((a : ℂ)+b)/2+1) * v a b := by
  cases a <;> cases b <;> simp [casimir,Jz,Jp,Jm,Nat.cast_succ] <;> ring

def Sector (n : ℕ) (v : Ket) : Prop := ∀ a b, a+b ≠ n → v a b = 0

theorem sector_eigen (v : Ket) (n : ℕ) (h : Sector n v) : casimir v = fun a b => ((n : ℂ)/2) * ((n : ℂ)/2+1) * v a b := by
  funext a b
  rw [spectrum_at]
  by_cases hab : a+b=n
  · have hc : (a : ℂ)+b=n := by exact_mod_cast hab
    rw [hc]
  · rw [h a b hab]; simp

def monomial (a b : ℕ) : Ket := fun x y => if x = a ∧ y = b then 1 else 0

theorem monomial_sector (a b : ℕ) : Sector (a+b) (monomial a b) := by
  intro x y h
  simp only [monomial, ite_eq_right_iff]
  rintro ⟨rfl,rfl⟩
  exact (h rfl).elim

theorem monomial_nonzero (a b : ℕ) : monomial a b ≠ 0 := by
  intro h
  have he := congrFun (congrFun h a) b
  simpa [monomial] using he

#print axioms ladder_bracket
#print axioms z_plus_bracket
#print axioms z_minus_bracket
#print axioms spectrum_at
#print axioms sector_eigen
#print axioms monomial_sector
#print axioms monomial_nonzero
end
end LQG.Geometry.SpinCasimir
