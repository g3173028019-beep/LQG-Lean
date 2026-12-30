import Std

/-! Combinatorial spine of the physical parity-support bound: face
outputs have distinct outer parity pivots. At two incoming patterns
there is at most one unordered pair of colliding faces. The tree
theorem certifies that local three-choice continuations yield distinct
joint parity words even if the choices depend on the previous word. -/
namespace LQG.Canonical.CubicDustParityBranching

/-- Project xor of two distinct face masks onto one private outer edge
per face: its support consists precisely of the two face labels. -/
theorem pairSupportUnique {F : Type} (a b c d : F) (hab : a≠b) (hcd : c≠d)
    (eqs : ∀k, (k=a ∨ k=b) ↔ (k=c ∨ k=d)) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have ha := (eqs a).mp (Or.inl rfl)
  have hb := (eqs b).mp (Or.inr rfl)
  grind

/-- At most two dirty labels even in the one plane containing both.
If a dirty face is in another plane, repeat/omit it in this budget. -/
theorem twoCleanOfFour : ∀a b : Fin 4, ∃u v : Fin 4,
    u≠v ∧ u≠a ∧ u≠b ∧ v≠a ∧ v≠b := by decide

inductive Word : Nat → Type
  | nil : Word 0
  | step {n : Nat} (i : Fin 3) (w : Word n) : Word (n+1)

inductive Choice : Nat → Type
  | leaf : Choice 0
  | fork {n : Nat} (label : Fin 3 → Nat)
      (unique : ∀ {i j}, label i=label j → i=j)
      (child : Fin 3 → Choice n) : Choice (n+1)

def realize : {n : Nat} → Choice n → Word n → List Nat
  | _, .leaf, .nil => []
  | _, .fork lab _ kid, .step i w => lab i :: realize (kid i) w

theorem distinctOutcomes {n : Nat} (t : Choice n) :
    ∀ {v w : Word n}, realize t v=realize t w → v=w := by
  induction t with
  | leaf =>
    intro v w _; cases v; cases w; rfl
  | fork lab uniq kid ih =>
    intro v w h
    cases v with
    | step i p =>
      cases w with
      | step j q =>
        change lab i :: realize (kid i) p = lab j :: realize (kid j) q at h
        obtain ⟨h0,h1⟩:=List.cons.inj h
        have ij : i=j := uniq h0
        subst j
        have pq : p=q := ih i h1
        cases pq
        rfl

def numberWords : Nat → Nat
  | 0 => 1
  | n+1 => 3*numberWords n

theorem ternaryBound (m : Nat) : numberWords m=3^m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [numberWords, ih, Nat.pow_succ]; omega

#print axioms pairSupportUnique
#print axioms twoCleanOfFour
#print axioms distinctOutcomes
#print axioms ternaryBound
end LQG.Canonical.CubicDustParityBranching
