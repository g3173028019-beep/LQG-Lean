import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace LQG.Geometry.TetraGrasp
noncomputable section
abbrev Spinor := ℂ × ℂ
abbrev T := Spinor → Spinor → Spinor → Spinor → ℂ
def eps (x y : Spinor) : ℂ := x.1*y.2-x.2*y.1
def act (a b c d : ℂ) (x : Spinor) : Spinor := (a*x.1+b*x.2,c*x.1+d*x.2)
theorem det_action (a b c d : ℂ) (x y : Spinor) : eps (act a b c d x) (act a b c d y) = (a*d-b*c)*eps x y := by simp [eps,act]; ring

def pair (u v : ℂ) : T := fun x y z w => u*eps x y*eps z w + v*eps x z*eps y w
theorem invariant (a b c d u v : ℂ) (hg : a*d-b*c=1) (x y z w : Spinor) : pair u v (act a b c d x) (act a b c d y) (act a b c d z) (act a b c d w) = pair u v x y z w := by simp [pair,det_action,hg]

/-- Pair-channel Casimirs for spin half, 1 + the transposition. -/
def C12 (F : T) : T := fun x y z w => F x y z w + F y x z w
def C23 (F : T) : T := fun x y z w => F x y z w + F x z y w
def Q (F : T) : T := fun x y z w => Complex.I/4*(C12 (C23 F) x y z w-C23 (C12 F) x y z w)

theorem Q_pair (u v : ℂ) : Q (pair u v) = pair (Complex.I/4*(-u-2*v)) (Complex.I/4*(2*u+v)) := by
  funext x y z w
  simp only [Q,C12,C23,pair,eps]
  ring

def oriented (t : ℂ) : T := pair (t-Complex.I) (2*Complex.I)
theorem actual_eigenvector (t : ℂ) (ht : t^2=3) (x y z w : Spinor) : Q (oriented t) x y z w = (t/4)*oriented t x y z w := by
  unfold oriented
  rw [Q_pair]
  have h₁ : Complex.I/4*(-(t-Complex.I)-2*(2*Complex.I)) = (t/4)*(t-Complex.I) := by
    linear_combination -(1/4 : ℂ)*ht - (3/4 : ℂ)*Complex.I_sq
  have h₂ : Complex.I/4*(2*(t-Complex.I)+2*Complex.I) = (t/4)*(2*Complex.I) := by ring
  rw [h₁,h₂]
  simp only [pair]
  ring

theorem actual_eigenvector_nonzero (t : ℂ) : oriented t ≠ 0 := by
  intro h
  have h' := congrFun (congrFun (congrFun (congrFun h (1,0)) (1,0)) (0,1)) (0,1)
  simpa [oriented,pair,eps,Complex.I_ne_zero] using h'

theorem branches (x y z w : Spinor) : let r : ℂ := (Real.sqrt 3 : ℝ); Q (oriented r) x y z w = (r/4)*oriented r x y z w ∧ Q (oriented (-r)) x y z w = (-r/4)*oriented (-r) x y z w := by
  dsimp only
  have hr : ((Real.sqrt 3 : ℝ) : ℂ)^2=3 := by exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  exact ⟨actual_eigenvector _ hr _ _ _ _, actual_eigenvector _ (by rw [neg_sq,hr]) _ _ _ _⟩

#print axioms det_action
#print axioms invariant
#print axioms Q_pair
#print axioms actual_eigenvector
#print axioms actual_eigenvector_nonzero
#print axioms branches
end
end LQG.Geometry.TetraGrasp
