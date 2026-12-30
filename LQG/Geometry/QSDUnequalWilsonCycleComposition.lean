/- Universal orthogonal two-channel transfer identity underlying actual
fundamental Wilson multiplication for arbitrary unequal nonzero link spins.
The graph example has two edge-disjoint actual loops sharing a four-valent
vertex. The physical QSD/Master and recoupling argument is analytic. -/
namespace LQG.Geometry.QSDUnequalWilsonCycleComposition
open Lean.Grind
variable {R : Type} [CommRing R]
abbrev V (R:Type) := R × R
abbrev M (R:Type) := R × R × R × R
def dot (a b:V R) := a.1*b.1+a.2*b.2
def trans (a b c d:V R) (t:R) : M R :=
 (a.1*c.1+t*b.1*d.1,a.1*c.2+t*b.1*d.2,
  a.2*c.1+t*b.2*d.1,a.2*c.2+t*b.2*d.2)
def mul (a b:M R) : M R :=
 (a.1*b.1+a.2.1*b.2.2.1,a.1*b.2.1+a.2.1*b.2.2.2,
  a.2.2.1*b.1+a.2.2.2*b.2.2.1,a.2.2.1*b.2.1+a.2.2.2*b.2.2.2)
def tr (a:M R) := a.1+a.2.2.2
theorem unequal_telescoping (a b c d e f:V R) (t u:R)
  (hc:dot c c=1) (hd:dot d d=1) (ho:dot c d=0) :
 mul (trans a b c d t) (trans c d e f u) =
 trans a b e f (t*u) := by
 simp [mul,trans,dot] at *
 grind
theorem cycle_trace (a b:V R) (t:R)
  (ha:dot a a=1) (hb:dot b b=1) :
 tr (trans a b a b t) = 1+t := by
 simp [tr,trans,dot] at *
 grind
-- Two physical Wilson cycles of the rigid ten-star graph.
def triangle : List (Nat×Nat) := [(0,1),(1,3),(0,3)]
def square : List (Nat×Nat) := [(0,8),(2,8),(2,9),(0,9)]
def oldNbr : List (List Nat) :=
 [[1,3,8,9],[0,3,4,5],[5,7,8,9],[0,1,4,7],[1,3,6,8],
  [1,2,7,9],[4,7,8,9],[2,3,5,6],[0,2,4,6],[0,2,5,6]]
def oldContains (e:Nat×Nat) := (oldNbr[e.1]?.getD []).contains e.2
theorem actual_crossing_cycles :
 ((triangle++square).all oldContains)=true ∧
 ((triangle++square).eraseDups.length)=7 ∧
 triangle.length=3 ∧ square.length=4 ∧
 (oldNbr[0]?.getD [])=[1,3,8,9] := by decide +kernel
#print axioms unequal_telescoping
#print axioms cycle_trace
#print axioms actual_crossing_cycles
end LQG.Geometry.QSDUnequalWilsonCycleComposition
