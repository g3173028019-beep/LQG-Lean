import LQG.Kinematics.AnalyticMeshSubarcRestriction
/-! Both the bare SU(2) holonomy and its surface-Weyl transform define
the same noncommutative ordered word on *every* finer graph in *every*
increasing parametrization of a common embedded arc. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh
open Lean.Grind Polymer.Tetra ClosedCarrier ClosedCarrier.Laws
open LQG.Kinematics.PetalOrientation (Spin)
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
structure GeometricRead (m:List (V R)) where
 value:(f:R→V R)→Atom f m→Spin R
 aligned:∀f g a b,sameCarrier a b→f a.lo=g b.lo→f a.hi=g b.hi→value g b=value f a
 opposite:∀f g a b,sameCarrier a b→f a.lo≠f a.hi→f a.lo=g b.hi→f a.hi=g b.lo→value g b=(value f a)⁻¹
def bare (m:List (V R))(A:(V R→Prop)→Spin R):GeometricRead m where
 value _ a:=directedValue A a
 aligned:=by
   intro f g a b same l u
   have e:before (g b.lo) (g b.hi)=before (f a.lo) (f a.hi):=by rw [l,u]
   unfold directedValue;rw [e,←same_key a b same]
 opposite:=by
   intro f g a b same ne l u
   have e:before (g b.lo) (g b.hi)=before (f a.hi) (f a.lo):=by rw [l,u]
   have eq:=swap_order ne;unfold directedValue;rw [e,←same_key a b same,propext eq]
   by_cases t:before (f a.lo) (f a.hi) <;> simp only [t,not_true_eq_false,not_false_eq_true,if_true,if_false,inv_inv]
def GeometricRead.acted {m:List (V R)}(W:GeometricRead m)(H:V R→R)(K:V R→Spin R):GeometricRead m where
 value f a:=weyl H K a (W.value f a)
 aligned:=by
   intro f g a b same l u
   simp only [weyl,←same_side a b H same,←l,←u,W.aligned f g a b same l u]
 opposite:=by
   intro f g a b same ne l u
   simp only [weyl,←same_side a b H same,←l,←u,W.opposite f g a b same ne l u,inv_mul,inv_inv,assoc]
theorem Rising.transplant {f g:R→V R}{a b c d l h:R}{m:List (V R)}(k:Rising f g a b c d)
 (W:GeometricRead m)(T:Tree f m l h)(low:a≤l)(high:h≤b):
 ∃U:Tree g m (k.v l) (k.v h),readTree (W.value g) U=readTree (W.value f) T:=by
 induction T with
 | leaf e=>
   let bound:Subarc e a b:=⟨low,high⟩
   exact ⟨.leaf (k.subAtom e bound),W.aligned f g e _ (k.subImage e bound) (k.matchPoint _ bound.finishes.1).2 (k.matchPoint _ bound.finishes.2).2⟩
 | join L H il ih=>
   have l:=ordered_tree L;have h:=ordered_tree H
   obtain ⟨U,eu⟩:=il low (by grind)
   obtain ⟨V,ev⟩:=ih (by grind) high
   exact ⟨.join U V,by simp only [readTree,eu,ev]⟩
theorem Rising.any_subdivision {f g:R→V R}{a b c d l h:R}{m:List (V R)}(k:Rising f g a b c d)
 (W:GeometricRead m)(T:Tree f m l h)(U:Tree g m (k.v l) (k.v h))(low:a≤l)(high:h≤b):
 readTree (W.value g) U=readTree (W.value f) T:=by
 obtain ⟨V,eq⟩:=k.transplant W T low high
 exact (unique_transport (W.value g) U V).trans eq
#print axioms GeometricRead.acted
#print axioms Rising.any_subdivision
end LQG.Kinematics.AnalyticMesh
