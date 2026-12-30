import LQG.Kinematics.KSTorusScreeningPolynomial
/-! In an actual flat three-torus take a fundamental Wilson on the
x circle localized at y,z. Compare with the two parallel Wilson
loops at opposite y angles. Translation in y acts by multiplication
of genuine circle coordinates; an arbitrary other z cannot enter. -/
namespace LQG.Kinematics.KS.RiggedFlatPair
open Lean.Grind
open OneRank.Torus
variable {R:Type}[CommRing R]
def conj (u:C R):C R:=(u.1,-u.2)
theorem cancel (u z:C R)(hz:n2 z=1):mul (mul u z) (conj z)=u:=by
 have a:=congrArg (fun t:R=>u.1*t) hz;have b:=congrArg (fun t:R=>u.2*t) hz
 apply Prod.ext <;> dsimp [mul,conj,n2] at * <;> grind
theorem id (z:C R):mul one z=z:=by apply Prod.ext <;> dsimp [mul,one] <;> grind
theorem antipode (z:C R):mul (neg one) z=neg z:=by apply Prod.ext <;> dsimp [mul,one,neg] <;> grind
theorem commutes (u z:C R):mul u (neg z)=neg (mul u z):=by
 apply Prod.ext <;> dsimp [mul,neg] <;> grind
def Pair (z w:C R):Prop:=w=z ∨ w=neg z
theorem true_little (u z:C R)(hz:n2 z=1):
 Pair z (mul u z) ↔ u=one ∨ u=neg one:=by
 constructor
 · rintro (h|h)
   · left;exact (cancel u z hz).symm.trans ((congrArg (fun w=>mul w (conj z)) (h.trans (id z).symm)).trans (cancel one z hz))
   · right;exact (cancel u z hz).symm.trans ((congrArg (fun w=>mul w (conj z)) (h.trans (antipode z).symm)).trans (cancel (neg one) z hz))
 · rintro (rfl|rfl)
   · exact .inl (id z)
   · exact .inr (antipode z)
def tripleTranslate (x y z ux uy uz:C R):C R×C R×C R:=(mul ux x,mul uy y,mul uz z)
/-- Set equality of the one or two real x-circle supports:
all x holonomies are present, y and z are measured transversely. -/
theorem joint (u v y z:C R)(hy:n2 y=1)(hz:n2 z=1):
 (Pair y (mul u y) ∧ mul v z=z) ↔ (u=one ∨ u=neg one) ∧ v=one:=by
 rw [true_little u y hy]
 constructor
 · rintro ⟨hu,hv⟩;refine ⟨hu,?_⟩
   exact (cancel v z hz).symm.trans ((congrArg (fun w=>mul w (conj z)) (hv.trans (id z).symm)).trans (cancel one z hz))
 · rintro ⟨hu,rfl⟩;exact ⟨hu,id z⟩
/-- The adjoint of the coarse-pair assignment on finitely many
transverse patches. Its coefficient at one pair receives the sum
of both possible single-loop representatives, not their average. -/
def ketOverlap [DecidableEq (C R)](z w:C R)(f:C R→R):R:=
 (if z=w then f w else 0)+(if z=neg w then f (neg w) else 0)
theorem adjoint_pair [DecidableEq (C R)](z:C R)(distinct:z≠neg z)(f:C R→R):
 ketOverlap z z f+ketOverlap (neg z) z f=f z+f (neg z):=by
 simp [ketOverlap,distinct,Ne.symm distinct];grind
theorem forced (wSingle wPair:R)(adj:wPair=wSingle+wSingle):wPair=2*wSingle:=by grind
#print axioms true_little
#print axioms joint
#print axioms adjoint_pair
end LQG.Kinematics.KS.RiggedFlatPair
