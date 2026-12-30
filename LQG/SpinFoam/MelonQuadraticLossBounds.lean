import LQG.SpinFoam.MelonDampingJetExact
import LQG.SpinFoam.MelonLossAlgebra

/-! A regular physical face return has modulus defect which is
exactly quadratic in its four real projective mismatch variables,
with smooth variable coefficients. A derivative in a phase direction
holding these four coordinates fixed preserves the quadratic form.
This core module checks the signed quadratic coefficient inequality
needed to absorb any such differentiated coefficients into the
same loss, using no assumption of independent face boosts. -/
namespace LQG.SpinFoam.DampedDerivative
open Lean.Grind Std
variable {S : Type} [Field S] [LE S] [LT S] [LawfulOrderLT S] [IsLinearOrder S] [OrderedRing S]

theorem signed_cross_budget (a x y K : S) (K0 : 0≤K)
    (ha0 : -K≤a) (ha1 : a≤K) :
    -K*(x^2+y^2)≤2*a*x*y ∧ 2*a*x*y≤K*(x^2+y^2) := by
  have P:=OrderedRing.sq_nonneg (a:=x-y)
  have Q:=OrderedRing.sq_nonneg (a:=x+y)
  have L:=OrderedRing.mul_nonneg K0 P
  have U:=OrderedRing.mul_nonneg K0 Q
  by_cases h:0≤x*y
  · have A:=OrderedRing.mul_le_mul_of_nonneg_right ha0 h
    have B:=OrderedRing.mul_le_mul_of_nonneg_right ha1 h
    constructor <;> grind
  · have h':x*y≤0 := by grind
    have A:=OrderedRing.mul_le_mul_of_nonpos_right ha0 h'
    have B:=OrderedRing.mul_le_mul_of_nonpos_right ha1 h'
    constructor <;> grind

def sumFour (f : Fin 4→S) : S := f 0+f 1+f 2+f 3

def fourNormSq (x : Fin 4→S) : S := sumFour (fun i=>x i^2)

def quadraticFour (a : Fin 4→Fin 4→S) (x : Fin 4→S) : S :=
  sumFour (fun i=>sumFour (fun j=>a i j*x i*x j))

theorem quadratic_row_budget (a : Fin 4→S) (x : Fin 4→S) (i : Fin 4) (K : S)
    (hK:0≤K) (h:∀j,-K≤a j ∧ a j≤K) :
    -K*(4*x i^2+fourNormSq x)≤2*sumFour (fun j=>a j*x i*x j) ∧
      2*sumFour (fun j=>a j*x i*x j)≤K*(4*x i^2+fourNormSq x) := by
  have H0:=signed_cross_budget (a 0) (x i) (x 0) K hK (h 0).1 (h 0).2
  have H1:=signed_cross_budget (a 1) (x i) (x 1) K hK (h 1).1 (h 1).2
  have H2:=signed_cross_budget (a 2) (x i) (x 2) K hK (h 2).1 (h 2).2
  have H3:=signed_cross_budget (a 3) (x i) (x 3) K hK (h 3).1 (h 3).2
  unfold fourNormSq sumFour
  constructor <;> grind

theorem quadratic_four_budget (a : Fin 4→Fin 4→S) (x : Fin 4→S) (K : S)
    (hK:0≤K) (h:∀i j,-K≤a i j ∧ a i j≤K) :
    -(4*K)*fourNormSq x≤quadraticFour a x ∧ quadraticFour a x≤4*K*fourNormSq x := by
  have R0:=quadratic_row_budget (a 0) x 0 K hK (h 0)
  have R1:=quadratic_row_budget (a 1) x 1 K hK (h 1)
  have R2:=quadratic_row_budget (a 2) x 2 K hK (h 2)
  have R3:=quadratic_row_budget (a 3) x 3 K hK (h 3)
  unfold quadraticFour fourNormSq sumFour at *
  constructor <;> grind

theorem quadratic_coercive_derivative_budget
    (a : Fin 4→Fin 4→S) (x : Fin 4→S) (K c δ : S)
    (K0:0≤K) (c0:0<c)
    (h:∀i j,-K≤a i j ∧ a i j≤K)
    (coercive : c*fourNormSq x≤δ) :
    -(4*K/c*δ)≤quadraticFour a x ∧ quadraticFour a x≤4*K/c*δ := by
  have B:=quadratic_four_budget a x K K0 h
  have P4 : (0:S)≤4 := by have H:=OrderedRing.zero_lt_one (R:=S);grind
  have P : 0≤4*(K*c⁻¹) := OrderedRing.mul_nonneg P4
    (OrderedRing.mul_nonneg K0 (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr c0)))
  have A:=OrderedRing.mul_le_mul_of_nonneg_left coercive P
    -- the preceding factor is 4*(K*c⁻¹)
  have cn:c≠0 := fun E=>by rw [E] at c0;grind
  have E:4*(K*c⁻¹)*(c*fourNormSq x)=4*K*fourNormSq x := by grind
  rw [E] at A
  rw [Field.div_eq_mul_inv]
  constructor <;> grind

#print axioms signed_cross_budget
#print axioms quadratic_four_budget
#print axioms quadratic_coercive_derivative_budget
end LQG.SpinFoam.DampedDerivative
