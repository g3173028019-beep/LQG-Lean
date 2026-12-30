import LQG.Kinematics.KSQSDBareClockResourceObstruction

/-! Exact noncommuting two-factor word regrouping behind the joint
tag-size/copy-number estimate. Only tag letters commute with clock
letters; their order within each actual subsystem is never changed. -/
namespace LQG.Kinematics.KSQSDBareClockThreshold
open Lean.Grind

section Words
variable {R : Type} [Semiring R]

def mixed (d t : Nat→R) : List (Bool×Nat) → R
  | [] => 1
  | (false,i)::l => t i*mixed d t l
  | (true,i)::l => d i*mixed d t l

def drivers (d : Nat→R) : List (Bool×Nat) → R
  | [] => 1
  | (false,_)::l => drivers d l
  | (true,i)::l => d i*drivers d l

def tagged (t : Nat→R) : List (Bool×Nat) → R
  | [] => 1
  | (false,i)::l => t i*tagged t l
  | (true,_)::l => tagged t l

theorem commutes_across (d t : Nat→R) (h : ∀ i k,t i*d k=d k*t i)
    (i : Nat) (l : List (Bool×Nat)) :
    t i*drivers d l=drivers d l*t i := by
  induction l with
  | nil => simp [drivers,Semiring.one_mul,Semiring.mul_one]
  | cons p l ih =>
    obtain ⟨b,k⟩:=p
    cases b with
    | false => exact ih
    | true =>
      simp only [drivers]
      rw [←Semiring.mul_assoc (t i) (d k) (drivers d l),h,
        Semiring.mul_assoc,ih,←Semiring.mul_assoc]

theorem regroup (d t : Nat→R) (h : ∀ i k,t i*d k=d k*t i)
    (l : List (Bool×Nat)) : mixed d t l=drivers d l*tagged t l := by
  induction l with
  | nil => simp [mixed,drivers,tagged,Semiring.one_mul]
  | cons p l ih =>
    obtain ⟨b,k⟩:=p
    cases b with
    | true =>
      simp only [drivers,tagged,mixed]
      rw [ih,Semiring.mul_assoc]
    | false =>
      simp only [drivers,tagged,mixed]
      rw [ih,←Semiring.mul_assoc (t k) (drivers d l) (tagged t l),
        commutes_across d t h k l,Semiring.mul_assoc]

end Words

/-- The full tagged macroscopic AL projection annihilates all powers in
every sufficiently short polynomial, regardless of its time coefficients. -/
def polyRead : List (Nat×Rat) → (Nat→Rat) → Rat
  | [],_ => 0
  | (k,c)::l,f => c*f k+polyRead l f

theorem polynomial_blind (l : List (Nat×Rat)) (f : Nat→Rat) (r : Nat)
    (deg : ∀ z∈l, z.1<r) (dead : ∀ k<r,f k=0) : polyRead l f=0 := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    obtain ⟨k,c⟩:=z
    have hk:=deg (k,c) (by simp)
    have hl:=ih (fun z hz=>deg z (List.mem_cons_of_mem _ hz))
    simp [polyRead,dead k hk,hl,Semiring.mul_zero] <;> decide +kernel

#print axioms regroup
#print axioms polynomial_blind
end LQG.Kinematics.KSQSDBareClockThreshold
