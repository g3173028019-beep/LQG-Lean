import LQG.Kinematics.ALTorusTwistedChargeLittleGroup
/-! Discrete flux on a genuine cubical compact SO(3) four-torus.
Fix one anti-commuting pair to the standard i,j by gauge. Every remaining
handle has a forced quaternionic axis up to sign. The last commutator is
the Pfaffian consistency bit; a rank-four lift-sign array has no flat
configuration. The rank-two linearized cell coboundary splits into three
wedge maps with independent nonzero pivots, i.e. only gauge zero modes. -/
namespace LQG.Kinematics.CubicalTwist
open Lean.Grind
open LQG.Kinematics.PetalOrientation
open LQG.Kinematics.TorusTwistCharge (comm choice signed sgn qi qj qk lift_classification)
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def bit (a b c d:Bool):Bool:=(a && d) ^^ (b && c)
theorem cross_sign (a b c d e f z:Bool):
 comm (signed (R:=R) e (choice a b)) (signed f (choice c d)) z ↔ z=bit a b c d:=by
 cases a <;>cases b <;>cases c <;>cases d <;>cases e <;>cases f <;>cases z <;>
  simp [bit,comm,signed,choice,sgn,qi,qj,qk,Q.eye,Q.prod,V.scale,V.dot,V.plus,V.cross,V.zero,Q.mk.injEq,V.mk.injEq] <;>grind
theorem pfaffian (u v:Spin R)(a b c d z:Bool)
 (u1:comm u.val qi a)(u2:comm u.val qj b)
 (v1:comm v.val qi c)(v2:comm v.val qj d):
 comm u.val v.val z ↔ z=bit a b c d:=by
 obtain ⟨e,eu⟩:=(lift_classification u a b).mp ⟨u1,u2⟩
 obtain ⟨f,ev⟩:=(lift_classification v c d).mp ⟨v1,v2⟩
 rw [eu,ev,cross_sign]
def component {I:Type}(a z:I→R)(i j:I):R:=a i*z j-a j*z i
theorem tangent_only_gauge {I:Type}(a z:I→R)(i:I)(p:a i≠0):
 (∀k l,component a z k l=0) ↔ ∃b:R,∀k,z k=b*a k:=by
 constructor
 · intro all
   refine ⟨z i/a i,?_⟩;intro k
   have h:=all i k;dsimp [component] at h
   have div:(z i/a i)*a i=z i:=by grind
   grind
 · rintro ⟨b,h⟩ k l
   dsimp [component];rw [h k,h l];grind
theorem standard_axes (x y z:R):component (fun b:Bool=>if b then 2 else 0)
 (fun b:Bool=>if b then x else y) true false=2*y:=by dsimp [component];grind
#print axioms pfaffian
#print axioms tangent_only_gauge
end LQG.Kinematics.CubicalTwist
