import Std.Tactic

/-! Exact arbitrary-order noncommutative commutator expansion and
its positive Pascal majorant, used for the true nested volume-tail
estimates on finite graph spin windows. -/
namespace LQG.Kinematics.KS.IteratedVolumeCommutator
open Lean.Grind

def next (p : Nat × Nat) : List (Nat × Nat) :=
  [(p.1+1,p.2),(p.1,p.2+1)]
def paths : Nat → List (Nat × Nat)
  | 0 => [(0,0)]
  | n+1 => (paths n).flatMap next

section
variable {A : Type} [Ring A]
def br (a b : A) := a*b-b*a
def leftPow (a : A) : Nat → A
  | 0 => 1
  | n+1 => a*leftPow a n
def ad (a b : A) : Nat → A
  | 0 => b
  | n+1 => br a (ad a b n)
def term (a b : A) (p : Nat × Nat) :=
  ad a b p.1 * leftPow a p.2
def total (a b : A) : List (Nat × Nat) → A
  | [] => 0
  | p::xs => term a b p+total a b xs

theorem total_append (a b : A) (p q : List (Nat × Nat)) :
    total a b (p++q)=total a b p+total a b q := by
  induction p with
  | nil => simp [total] <;> grind
  | cons x xs ih =>
    simp only [List.cons_append,total,ih]
    grind

theorem term_ladder (a b : A) (r s : Nat) :
    a*term a b (r,s)=term a b (r+1,s)+term a b (r,s+1) := by
  simp only [term,ad,leftPow,br]
  grind [Semiring.mul_assoc]

theorem layer (a b : A) (xs : List (Nat × Nat)) :
    total a b (xs.flatMap next)=a*total a b xs := by
  induction xs with
  | nil => simp [total] <;> grind
  | cons p xs ih =>
    rcases p with ⟨r,s⟩
    simp only [List.flatMap_cons,total_append,next,total,ih]
    rw [Semiring.add_zero, ←term_ladder, Semiring.left_distrib]

/-- Every left multiplication generates exactly one ad branch
and one right-power branch. No commuting operators assumed. -/
theorem exact_word_expansion (a b : A) (n : Nat) :
    leftPow a n*b=total a b (paths n) := by
  induction n with
  | zero => simp [leftPow,paths,total,term,ad] <;> grind
  | succ n ih =>
    simp only [leftPow,paths,layer]
    rw [←ih, Semiring.mul_assoc]

end
section
variable {R : Type} [CommRing R]
def weight (u v : R) (p : Nat × Nat) := u^p.1*v^p.2
def mass (u v : R) : List (Nat × Nat) → R
  | [] => 0
  | p::xs => weight u v p+mass u v xs

theorem mass_append (u v : R) (p q : List (Nat × Nat)) :
    mass u v (p++q)=mass u v p+mass u v q := by
  induction p with
  | nil => simp [mass] <;> grind only
  | cons x xs ih =>
    simp only [List.cons_append,mass,ih]
    grind only

theorem mass_layer (u v : R) (xs : List (Nat × Nat)) :
    mass u v (xs.flatMap next)=(u+v)*mass u v xs := by
  induction xs with
  | nil => simp [mass] <;> grind only
  | cons p xs ih =>
    rcases p with ⟨r,s⟩
    simp only [List.flatMap_cons,mass_append,next,mass,weight,ih,Semiring.pow_succ]
    grind only

/-- Exact scalar majorant for any order, without replacing a
noncommutative operator by its classical symbol. -/
theorem exact_mass (u v : R) (n : Nat) :
    mass u v (paths n)=(u+v)^n := by
  induction n with
  | zero => simp [paths,mass,weight,Semiring.pow_zero] <;> grind only
  | succ n ih =>
    simp only [paths,mass_layer,ih,Semiring.pow_succ]
    grind only
end

section
variable {A : Type} [Ring A]

/-- Odd center parity gives zero compression on a cylinder fixed
by that center. The factor two is kept explicit for general rings. -/
theorem odd_compression (C P X : A)
    (hl:P*C=P) (hr:C*P=P) (hodd:C*X= -(X*C)) :
    P*X*P+P*X*P=0 := by
  have h : P*X*P= -(P*X*P) := by
    calc
      P*X*P=(P*C)*X*P := by rw [hl]
      _=P*(C*X)*P := by grind
      _=P*(-(X*C))*P := by rw [hodd]
      _= -(P*X*(C*P)) := by grind
      _= -(P*X*P) := by rw [hr]
  grind

end
end LQG.Kinematics.KS.IteratedVolumeCommutator
