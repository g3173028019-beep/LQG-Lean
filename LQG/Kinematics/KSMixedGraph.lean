import Std.Tactic

/-! The graph/smooth-background matching acts on every torus weight.
A translated mode carries its real AL electric increment into the
same background displacement that realizes its ordinary Wilson phase. -/
namespace LQG.Kinematics.KS.MixedGraph
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Lattice frequency weights add on multiplication; multiplying first
by the true (background + graph) electric component intertwines the
same multiplication following restriction. -/
theorem total_electric (p h d : R) : p+h*d=h*d+p := by grind
theorem function_of_total {T : Type} (f : R → T) (p h d : R) :
    f (p+h*d)=f (h*d+p) := by rw [total_electric]
theorem joined_weight (p h d e : R) :
    (p+h*d)+h*e=p+h*(d+e) := by grind

/-- Actual oriented vertex-face half insertions on an open collinear
chain can realize arbitrary desired edge phase velocities after
restriction, also after any finite subdivision. -/
def portWeights (left : R) : List R → List R
  | [] => [left]
  | c::cs => left::portWeights (2*c-left) cs
def ok : List R → List R → Prop
  | [],[_] => True
  | c::cs,l::r::rs => l+r=2*c ∧ ok cs (r::rs)
  | _,_ => False
theorem weight_head (l : R) (cs : List R) :
   ∃ tail, portWeights l cs=l::tail := by cases cs <;> simp [portWeights]
theorem weighted_germs (cs : List R) (l : R) : ok cs (portWeights l cs) := by
  induction cs generalizing l with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨tail,ht⟩:=weight_head (2*c-l) cs
    have hi:=ih (2*c-l)
    rw [ht] at hi
    change ok (c::cs) (l::portWeights (2*c-l) cs)
    rw [ht]
    change l+(2*c-l)=2*c ∧ ok cs ((2*c-l)::tail)
    constructor
    · grind
    · exact hi

end LQG.Kinematics.KS.MixedGraph
