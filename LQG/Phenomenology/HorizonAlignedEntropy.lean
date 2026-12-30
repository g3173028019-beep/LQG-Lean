import Std
/-! Uniqueness of the all-aligned spherical fusion path for an arbitrary
ordered positive-colour word, with the true triangle/parity constraints.
The area-level inequality in HorizonMixedAreaEnsemble removes the upper
wall on the whole shell. -/
namespace LQG.Phenomenology.HorizonAlignedEntropy
def chargeSum : List Nat → Nat
  | [] => 0
  | b::v => b+chargeSum v
def legal (a b c:Nat) : Prop :=
    c≤a+b ∧ a≤b+c ∧ b≤a+c ∧ (a+b-c)%2=0
def follows : Nat → List Nat → List Nat → Prop
  | _, [], [] => True
  | a, b::v, c::w => legal a b c ∧ follows c v w
  | _, _, _ => False
def finish : Nat → List Nat → Nat
  | a, [] => a
  | _, c::w => finish c w
def tops : Nat → List Nat → List Nat
  | _, [] => []
  | a, b::v => (a+b)::tops (a+b) v

theorem endpoint (a:Nat) (v:List Nat) :
    finish a (tops a v)=a+chargeSum v := by
  induction v generalizing a with
  | nil => simp [finish,tops,chargeSum]
  | cons b v ih => simp only [tops,finish,chargeSum];rw [ih];omega
theorem realized (a:Nat) (v:List Nat) : follows a v (tops a v) := by
  induction v generalizing a with
  | nil => trivial
  | cons b v ih =>
    exact ⟨by dsimp [legal];omega, ih _⟩

theorem bound (a:Nat) (v w:List Nat) (h:follows a v w) :
    finish a w≤a+chargeSum v := by
  induction v generalizing a w with
  | nil =>
    cases w with
    | nil => simp [finish,chargeSum]
    | cons c w => contradiction
  | cons b v ih =>
    cases w with
    | nil => contradiction
    | cons c w =>
      obtain ⟨ha,hp⟩:=h
      have h1 : c≤a+b := ha.1
      have h2:=ih c w hp
      change finish c w≤a+(b+chargeSum v);omega

theorem unique_max (a:Nat) (v w:List Nat) (h:follows a v w)
    (he:finish a w=a+chargeSum v) : w=tops a v := by
  induction v generalizing a w with
  | nil =>
    cases w with
    | nil => rfl
    | cons c w => contradiction
  | cons b v ih =>
    cases w with
    | nil => contradiction
    | cons c w =>
      obtain ⟨ha,hp⟩:=h
      have h1 : c≤a+b := ha.1
      have h2:=bound c v w hp
      change finish c w=a+(b+chargeSum v) at he
      have hc:c=a+b := by omega
      subst c
      have h3 : finish (a+b) w = a+b+chargeSum v := by omega
      rw [ih (a+b) w hp h3];rfl
end LQG.Phenomenology.HorizonAlignedEntropy
#print axioms LQG.Phenomenology.HorizonAlignedEntropy.unique_max
