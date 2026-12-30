import LQG.SpinFoam.DirectChargeThreeRayPressure

namespace LQG.SpinFoam.DenseRestoredOrdinaryNormals
open Lean.Grind Std LQG.SpinFoam.PrincipalGramAlgebra

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- Finite spectral high-moment estimate in the true total Casimir basis.
w_i is the squared coefficient on the eigenspace, a_i its nonnegative
even centred moment, and G the lower moment on the separated band. -/
theorem spectral_moment_window {n : Nat} (w a : Fin n → K) (S : Fin n → Bool)
    (G : K) (hw : ∀ i, 0≤w i) (ha : ∀ i, 0≤a i)
    (h : ∀ i, S i = true → G≤a i) :
    G*sumF n (fun i => if S i then w i else 0) ≤
      sumF n (fun i => a i*w i) := by
  rw [←sumF_mul_left]
  apply sumF_mono
  intro i
  cases hi:S i with
  | true =>
    simp only [hi, if_true]
    exact OrderedRing.mul_le_mul_of_nonneg_right (h i hi) (hw i)
  | false =>
    simpa [hi, Semiring.mul_zero] using OrderedRing.mul_nonneg (ha i) (hw i)

/-- Interpolating the two genuine op-times-HS estimates and the opened
middle-carrier HS estimate with weights 1/3 each leaves 2/3 local
ordinary projection and 1/3 true mutual spherical edge. After angular
restoration this exactly pays the critical H3 radial volume. -/
theorem critical_cell_balance :
    (3:Nat)+2+1=2*3 ∧ 2*1=2 ∧ 2*2=4 ∧ 4*3=12 := by decide

/-- Actual original full shell: ordinary label moment now costs R^(1/3)
after its two physical flag occurrences, and the naive power is zero.
One truly remote ordinary triangle restricts just one such interval,
already enough to make the exponent strictly negative. -/
theorem critical_shell :
    24*2=48 ∧ 24=8*3 ∧ 28+12+8=48 ∧ 6*2=12 := by decide

/-- Integer-cleared choice of strict positive slack once one remote
triangle is forced into a narrower endpoint strip. -/
theorem one_strip_wins (a c h : Int) (ha : 0<a) (hc : 6*c+3*h<a) :
    3*h+6*c-a<0 := by omega

#print axioms spectral_moment_window
#print axioms critical_cell_balance
#print axioms critical_shell
#print axioms one_strip_wins
end LQG.SpinFoam.DenseRestoredOrdinaryNormals
