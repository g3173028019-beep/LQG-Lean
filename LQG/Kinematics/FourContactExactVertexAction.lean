import LQG.Kinematics.FourContactOpenArcs
/-! A contact-preserving change of continuous phases must induce one
of exactly the eight restrictions also realized by actual all-space
spatial symmetries. The upper bound uses only one circle and the
intermediate-value theorem along its four explicit rational quarter arcs,
not a choice of smooth or integer lift on that circle. -/
namespace LQG.Kinematics.Trefoil.TorusKnot.Intersection.Four.Arcs
open Lean.Grind DeckStabilizer
universe u
private theorem all4 {P:Mark→Prop}:(P .E ∧ P .N ∧ P .W ∧ P .S) ↔ ∀x,P x:=
  ⟨fun ⟨a,b,c,d⟩ x=>by cases x <;> assumption,fun h=>⟨h _,h _,h _,h _⟩⟩
private local instance decMark (P:Mark→Prop) [DecidablePred P]:Decidable (∀x,P x):=
  decidable_of_iff _ all4
def table (e n w s:Mark):Mark→Mark | .E=>e | .N=>n | .W=>w | .S=>s
private theorem finite_cycle_test:∀e n w s:Mark,
    let f:=table e n w s
    (∀x y,f x=f y→x=y) → (∀x,f (next x)≠opposite (f x)) →
      (∀x,f x=image .positive e x) ∨ (∀x,f x=image .negative e x):=by decide
theorem square_group (f:Mark→Mark) (inj:∀x y,f x=f y→x=y)
    (no:∀x,f (next x)≠opposite (f x)):∃s:Sense,f=image s (f .E):=by
  let g:=table (f .E) (f .N) (f .W) (f .S)
  have gg:g=f:=funext fun j=>by cases j <;> rfl
  have H:=finite_cycle_test (f .E) (f .N) (f .W) (f .S)
  change (∀x y,g x=g y→x=y)→(∀x,g (next x)≠opposite (g x))→
    (∀x,g x=image .positive (f .E) x) ∨ (∀x,g x=image .negative (f .E) x) at H
  rw [gg] at H
  rcases H inj no with p|q
  · exact ⟨.positive,funext p⟩
  · exact ⟨.negative,funext q⟩
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
theorem physical_upper {l r:R} (h:Radii l r) (P:Phase R→Phase R)
    (injective:∀x y,P x=P y→x=y) (iv:IV P) (f:Mark→Mark)
    (onto:∀k,∃j,f j=k) (hits:∀j,P (phase j)=phase (f j)):
    (∃s:Sense,f=image s (f .E)) ∧ realized l r f:=by
  have inj:∀x y,f x=f y→x=y:=by
    intro x y g;exact distinct (Subtype.ext (injective _ _ ((hits x).trans ((congrArg phase g).trans (hits y).symm))))
  obtain ⟨s,eq⟩:=square_group f inj (no_opposite P injective iv f onto hits)
  exact ⟨⟨s,eq⟩,eq ▸ all_eight h s _⟩
theorem inequivalent_rows (s t:Sense) (a b:Mark)
    (e:image s a=image t b):s=t ∧ a=b:=by
  have atE:=congrFun e .E;have atN:=congrFun e .N
  cases s <;> cases t <;> cases a <;> cases b <;>
    first | exact ⟨rfl,rfl⟩ | contradiction
#print axioms finite_cycle_test
#print axioms physical_upper
end LQG.Kinematics.Trefoil.TorusKnot.Intersection.Four.Arcs
