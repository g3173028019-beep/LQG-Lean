import Std.Tactic

/-! Original-QSD physical cycle refinement: exact recovery of the
old Gram algebra from actual inner pair Casimirs, and an infinite
family of exactly invisible old magnetic multipoles. -/
namespace LQG.Kinematics.KS.QSDCycleGramRecovery
open Lean.Grind

section
variable {R : Type} [CommRing R]

theorem recover_inserted (g t A invA c : R)
    (ht:t=A*g+c) (ha:invA*A=1) :
    invA*(t-c)=g := by grind

theorem recover_other (g t a b sInv p q joint quarter half : R)
    (ht:t=g+q*a*sInv*half+p*b*sInv*half+joint*quarter) :
    t-q*a*sInv*half-p*b*sInv*half-joint*quarter=g := by grind only

theorem recover_diagonal (g t a sInv p c : R)
    (ht:t=g+p*(a*sInv+c)) : t-p*(a*sInv+c)=g := by grind only

end

section
variable {A : Type} [Ring A]
def br (a b : A) := a*b-b*a

/-- Exact operator product inside the actual isometric physical
code, not a claim that raw uncompressed products intertwine. -/
theorem code_product (U V B C : A) (h:U*V=1) :
    (V*B*U)*(V*C*U)=V*(B*C)*U := by
  have step : U*(V*(C*U))=C*U := by
    rw [←Semiring.mul_assoc, h, Semiring.one_mul]
  simp only [Semiring.mul_assoc]
  rw [step]

theorem code_bracket (U V B C : A) (h:U*V=1) :
    br (V*B*U) (V*C*U)=V*(br B C)*U := by
  simp only [br,code_product _ _ _ _ h]
  grind [Semiring.mul_assoc,Semiring.left_distrib,Semiring.right_distrib]

theorem exact_code_compression (U V B : A) (h:U*V=1) :
    U*(V*B*U)*V=B := by
  simp only [←Semiring.mul_assoc, h, Semiring.one_mul]
  rw [Semiring.mul_assoc, h, Semiring.mul_one]

end

-- Write the exact condition l(l+1)=2j(j+1) in integer spins.
-- It is equivalent to the negative Pell equation in the shifted odd variables.
def shift (p : Int×Int) : Int×Int :=
  (2*p.2+3*p.1+2, 3*p.2+4*p.1+3)

def tower : Nat → Int×Int
  | 0 => (0,0)
  | n+1 => shift (tower n)

theorem pell_shift (j l : Int) :
    (shift (j,l)).2*((shift (j,l)).2+1)-
      2*(shift (j,l)).1*((shift (j,l)).1+1)=
    l*(l+1)-2*j*(j+1) := by
  simp only [shift]
  grind only

theorem exact_blind (n : Nat) :
    (tower n).2*((tower n).2+1)=2*(tower n).1*((tower n).1+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h:=pell_shift (tower n).1 (tower n).2
    simp only [tower]
    grind

theorem admissible_rank (n : Nat) :
    0≤(tower n).1 ∧ 0≤(tower n).2 ∧ (tower n).2≤2*(tower n).1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [tower,shift]
    omega

theorem spin_grows (n : Nat) :
    (tower n).1<(tower (n+1)).1 := by
  have h:=admissible_rank n
  simp only [tower,shift]
  omega

theorem explicit_examples :
    tower 1=(2,3) ∧ tower 2=(14,20) ∧ tower 3=(84,119) := by decide

end LQG.Kinematics.KS.QSDCycleGramRecovery
