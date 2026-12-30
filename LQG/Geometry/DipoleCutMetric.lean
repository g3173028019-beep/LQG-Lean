import Std
namespace LQG.Geometry.DipoleCutMetric
open Lean.Grind
variable {R:Type} [CommRing R]
/-- Common individual face terms cancel exactly in a two-node pair-area
comparison. -/
theorem same_faces (k l c d:R):
 (k*(k+1)-c-d)-(l*(l+1)-c-d)=(k-l)*(k+l+1) := by grind

/-- Bounded per-step cluster spin change, expressed in twice-spin units,
accumulates across actual successive transfers without assuming fixed
intermediate color. -/
inductive Crossing : Nat→Nat→Nat→Prop where
 | nil (k:Nat):Crossing 0 k k
 | step {t a b c:Nat}: Crossing t a b -> b≤c+1 -> c≤b+1 -> Crossing (t+1) a c

theorem reach {t a b:Nat} (h:Crossing t a b):a≤b+t ∧ b≤a+t := by
 induction h with
 | nil => omega
 | step hp hd hu ih => omega

theorem matched_integer (k l t:Nat) (h:Crossing t (2*k) (2*l)):
 k≤l+t/2 ∧ l≤k+t/2 := by
 have e:=reach h;omega
#print axioms reach
#print axioms matched_integer
end LQG.Geometry.DipoleCutMetric
