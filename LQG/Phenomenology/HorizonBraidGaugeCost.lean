import Std
/-! Vanishing of every neighbouring cap kills every turning fundamental
fusion path, at all levels. This is the no common pure-braid-ray sector;
see horizon-braid-gauge-cost.md for the Jones path weights and entropy. -/
namespace LQG.Phenomenology.HorizonBraidGaugeCost
open Std Lean.Grind
def turn (n:Nat)(ys:List Bool):List Bool:=List.replicate n true++false::ys
theorem split_path (xs:List Bool):
    (∃n,xs=List.replicate n true) ∨ (∃n ys,xs=turn n ys):=by
  induction xs with
  | nil=>exact Or.inl ⟨0,rfl⟩
  | cons d xs ih=>
    cases d with
    | false=>exact Or.inr ⟨0,xs,rfl⟩
    | true=>
      rcases ih with ⟨n,h⟩|⟨n,ys,h⟩
      · exact Or.inl ⟨n+1,by rw [h,List.replicate_succ]⟩
      · exact Or.inr ⟨n+1,ys,by simp [h,turn,List.replicate_succ]⟩
variable {R:Type} [CommRing R]
theorem all_turns_vanish (f:List Bool→R)(w:Nat→R)
    (bottom:∀ys,f (turn 1 ys)=0)
    (cap:∀n ys,f (turn (n+2) ys)=w n*f (turn (n+1) (true::ys))):
    ∀n ys,f (turn (n+1) ys)=0:=by
  intro n
  induction n with
  | zero=>exact bottom
  | succ n ih=>
    intro ys
    rw [cap n ys,ih (true::ys)]
    grind
theorem straight_only (f:List Bool→R)(w:Nat→R)
    (invalid:∀ys,f (turn 0 ys)=0)(bottom:∀ys,f (turn 1 ys)=0)
    (cap:∀n ys,f (turn (n+2) ys)=w n*f (turn (n+1) (true::ys)))
    (xs:List Bool)(nz:f xs≠0):∃n,xs=List.replicate n true:=by
  rcases split_path xs with ok|⟨j,ys,h⟩
  · exact ok
  · subst xs
    cases j with
    | zero=>exact False.elim (nz (invalid ys))
    | succ j=>exact False.elim (nz (all_turns_vanish f w bottom cap j ys))
/-- Removing the rank-two fundamental multiplicity leaves exactly the
charge-three character, not a singlet or a threefold magnetic count. -/
theorem true_triple_weight (x y:R)(inv:x*y=1):
    (x+y)^3-2*(x+y)=x^3+x+y+y^3:=by grind
end LQG.Phenomenology.HorizonBraidGaugeCost
#print axioms LQG.Phenomenology.HorizonBraidGaugeCost.straight_only
