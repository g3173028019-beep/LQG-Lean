import LQG.Kinematics.AnalyticMeshOrientedCarrier
import LQG.Kinematics.WilsonGraphFrame
/-! One group variable per true unparametrized elementary carrier.
Opposite descriptions use its inverse, and products along the real
cut tree transform by their two outer Gauss frames only. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh
open Lean.Grind Polymer.Tetra ClosedCarrier ClosedCarrier.Laws
open LQG.Kinematics.PetalOrientation (Spin)
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
attribute [local instance] Classical.propDecidable
def directedValue (A:(V R→Prop)→Spin R){f:R→V R}{m:List (V R)}(a:Atom f m):Spin R:=
 if before (f a.lo) (f a.hi) then A (imageKey a) else (A (imageKey a))⁻¹
theorem oriented_read (A:(V R→Prop)→Spin R){f g:R→V R}{m:List (V R)}(a:Atom f m)(b:Atom g m)
 (same:sameCarrier a b)(inj:embedding f):
 (f a.lo=g b.lo ∧ f a.hi=g b.hi ∧ directedValue A b=directedValue A a) ∨
 (f a.lo=g b.hi ∧ f a.hi=g b.lo ∧ directedValue A b=(directedValue A a)⁻¹):=by
 have key:=same_key a b same
 rcases matched_orientation a b inj same with ⟨l,u⟩|⟨l,u⟩
 · left;refine ⟨l,u,?_⟩;simp only [directedValue,←key,←l,←u]
 · right;refine ⟨l,u,?_⟩;have anti:=swap_order (separated_ends a inj)
   simp only [directedValue,←key,←l,←u,anti]
   by_cases d:before (f a.lo) (f a.hi) <;> simp only [d,not_true_eq_false,not_false_eq_true,if_true,if_false,inv_inv]
def readTree {f:R→V R}{m:List (V R)}(A:Atom f m→Spin R){l h:R}:Tree f m l h→Spin R
 | .leaf a=>A a
 | .join s t=>readTree A s*readTree A t
def framed {f:R→V R}{m:List (V R)}(A:Atom f m→Spin R)(k:V R→Spin R)(a:Atom f m):Spin R:=
 k (f a.lo)*A a*(k (f a.hi))⁻¹
theorem gauge_tree {f:R→V R}{m:List (V R)}(A:Atom f m→Spin R)(k:V R→Spin R){l h:R}(T:Tree f m l h):
 readTree (framed A k) T=k (f l)*readTree A T*(k (f h))⁻¹:=by
 induction T with
 | leaf a=>rfl
 | join s t ih jh=>simp only [readTree,ih,jh,assoc,inv_left]
/-- Shared endpoint frames have not been identified a priori: this is
the exact residual at any splice for different incoming/outgoing germs. -/
theorem split_frames (u v k j x y:Spin R):
 (u*x*k⁻¹)*(j*y*v⁻¹)=u*(x*(k⁻¹*j)*y)*v⁻¹:=by simp only [assoc]
#print axioms oriented_read
#print axioms gauge_tree
end LQG.Kinematics.AnalyticMesh
