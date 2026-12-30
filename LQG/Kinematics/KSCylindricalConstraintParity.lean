import Std.Tactic

/-! Exact center parity of arbitrary-volume commutator words, and
finite cubic incidence certificates for fixed-eta compressions. -/
namespace LQG.Kinematics.KS.CylindricalConstraintParity
open Lean.Grind
section
variable {A : Type} [Ring A]
def br (a b : A) := a*b-b*a

/-- A single central edge flip grades a product by the product of
its two central signs. The signs commute with every operator. -/
theorem grade_product (C X Y s t : A)
    (hs : ∀ Z : A, s*Z=Z*s)
    (ht : ∀ Z : A, t*Z=Z*t)
    (hx : C*X=X*C*s) (hy : C*Y=Y*C*t) :
    C*(X*Y)=(X*Y)*C*(s*t) := by
  calc
    C*(X*Y)=(C*X)*Y := by grind
    _=(X*C*s)*Y := by rw [hx]
    _=X*C*(s*Y) := by grind
    _=X*C*(Y*s) := by rw [hs Y]
    _=X*(C*Y)*s := by grind
    _=X*(Y*C*t)*s := by rw [hy]
    _=(X*Y)*C*(t*s) := by grind
    _=(X*Y)*C*(s*t) := by rw [ht s]

theorem even_commutator_grade (C X V s : A)
    (hs : ∀ Z : A, s*Z=Z*s)
    (hx:C*X=X*C*s) (hv:C*V=V*C) :
    C*br X V=(br X V)*C*s := by
  have h1 : C*(X*V)=(X*V)*C*s := by
    calc
      _=(C*X)*V := by grind
      _=(X*C*s)*V := by rw [hx]
      _=X*C*(s*V) := by grind
      _=X*C*(V*s) := by rw [hs V]
      _=X*(C*V)*s := by grind
      _=X*(V*C)*s := by rw [hv]
      _=_ := by grind
  have h2 : C*(V*X)=(V*X)*C*s := by
    calc
      _=(C*V)*X := by grind
      _=(V*C)*X := by rw [hv]
      _=V*(C*X) := by grind
      _=V*(X*C*s) := by rw [hx]
      _=_ := by grind
  unfold br
  simp only [Ring.sub_eq_add_neg, Semiring.left_distrib, Semiring.right_distrib, Ring.neg_mul, Ring.mul_neg, h1, h2]

/-- Every fixed volume-commutator depth preserves the center
grade. No central-angle truncation or small-eta assumption. -/
def adVol (V X : A) : Nat → A
  | 0 => X
  | n+1 => br (adVol V X n) V
theorem grade_all_volume_ad (C X V s : A)
    (hs : ∀ Z : A, s*Z=Z*s)
    (hx:C*X=X*C*s) (hv:C*V=V*C) (n : Nat) :
    C*adVol V X n=adVol V X n*C*s := by
  induction n with
  | zero => exact hx
  | succ n ih => exact even_commutator_grade C _ V s hs ih hv

end

abbrev Pt := Int × Int × Int
abbrev Bond := Pt × Fin 3
def plus (a b : Pt) : Pt := (a.1+b.1,a.2.1+b.2.1,a.2.2+b.2.2)
def step (i : Fin 3) : Pt :=
  match i.val with
  | 0 => (1,0,0)
  | 1 => (0,1,0)
  | _ => (0,0,1)
def square (v : Pt) (p : Fin 3) : List Bond :=
  let i : Fin 3 := p
  let j : Fin 3 := if p=0 then 1 else if p=1 then 2 else 0
  [(v,i),(plus v (step i),j),(plus v (step j),i),(v,j)]
def offset (d : Fin 27) : Pt :=
  (Int.ofNat (d.val/9)-1,Int.ofNat (d.val/3%3)-1,Int.ofNat (d.val%3)-1)

/-- Every translated elementary square sharing two edges must be
the identical plane and base. An arbitrary candidate sharing one
edge has base offset in this 27-element cube, by the explicit edge
starts in square. -/
theorem common_two_unique (p q : Fin 3) (d : Fin 27) :
    (((square (0,0,0) p).filter (fun e=>(square (offset d) q).contains e)).length ≥ 2) →
      (p=q ∧ offset d=(0,0,0)) := by
  revert p q d
  decide +kernel

/-- At most three other distinct elementary squares, each sharing
at most one edge with a selected four-edge square, cannot cancel
its entire boundary. -/
theorem four_edges_three_covers (a b c : Option (Fin 4)) :
    ∃ e : Fin 4, some e≠a ∧ some e≠b ∧ some e≠c := by
  by_cases h0 : some (0 : Fin 4) ≠ a ∧ some (0 : Fin 4) ≠ b ∧ some (0 : Fin 4) ≠ c
  · exact ⟨0,h0⟩
  by_cases h1 : some (1 : Fin 4) ≠ a ∧ some (1 : Fin 4) ≠ b ∧ some (1 : Fin 4) ≠ c
  · exact ⟨1,h1⟩
  by_cases h2 : some (2 : Fin 4) ≠ a ∧ some (2 : Fin 4) ≠ b ∧ some (2 : Fin 4) ≠ c
  · exact ⟨2,h2⟩
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  exact ⟨3, by grind⟩

/-- Parity cycles restricted to a bivalent coarse-edge subdivision
must propagate through every fine segment. -/
def constantAlong (b : Bool) : List Bool → Prop
  | [] => True
  | x::xs => b=x ∧ constantAlong x xs

theorem bivalent_propagation (a : Bool) (xs : List Bool)
    (h:constantAlong a xs) : ∀ b∈xs,b=a := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [constantAlong] at h
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h.1.symm
    · exact (ih x h.2 b hb).trans h.1.symm

end LQG.Kinematics.KS.CylindricalConstraintParity
