import LQG.Kinematics.ALActualPathGroupoid
import LQG.Kinematics.AnalyticMeshGaussCentralCircle
/-! One actual generalized connection, not independent untyped
edge samples. For a base with noncommuting rebased loop transports,
the full generalized gauge little group on its connected path
component is a single common sign, including arbitrarily
discontinuous gauge functions. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom.CompactConnection
open Lean.Grind
open LQG.Kinematics.ClosedCarrier LQG.Kinematics.ClosedCarrier.Laws
open LQG.Kinematics.PetalOrientation
open Spin.Central
variable {P R:Type} [Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R]
 [OrderedRing R][Euclidean R]{S:Space P}
def fixesAll {A:Edge S R→Spin R}(good:Realizable A)(k:P→Spin R):Prop:=
 ∀p q (route:Paths S R p q),k p*hol good route=hol good route*k q
theorem central_comm (d:∀a b:R,2*a=2*b→a=b){k:Spin R}(z:k.val.v=V.zero)(g:Spin R):
 k*g=g*k:=by
 apply (commutes d k g).2;rw [z]
 apply V.ext <;> dsimp [V.zero,V.cross] <;> grind
theorem signs_everywhere {A:Edge S R→Spin R}(good:Realizable A)(d:∀a b:R,2*a=2*b→a=b)
 (p:P)(a b:Paths S R p p)(nonab:hol good a*hol good b≠hol good b*hol good a)
 (k:P→Spin R)(fixed:fixesAll good k):
 (k p=1 ∨ k p=minusOne) ∧ ∀q (route:Paths S R p q),k q=k p:=by
 let bank:Bool→Spin R:=fun t=>if t then hol good b else hol good a
 have inv:holds bank (k p):=by
   intro i;cases i
   · exact fixed p p a
   · exact fixed p p b
 have z:=(irreducible_bank d bank false true nonab (k p)).1 inv
 refine ⟨(signed_center _).1 z,?_⟩
 intro q route
 let u:=hol good route
 have left:k p*u=u*k q:=fixed _ _ route
 have same:u*k q=u*k p:=left.symm.trans (central_comm d z u)
 have cut:=congrArg (fun x:Spin R=>u⁻¹*x) same
 simpa only [inv_left] using cut
theorem full_little {A:Edge S R→Spin R}(good:Realizable A)(d:∀a b:R,2*a=2*b→a=b)
 (p:P)(reachable:∀q:P,Nonempty (Paths S R p q))(a b:Paths S R p p)
 (nonab:hol good a*hol good b≠hol good b*hol good a)(k:P→Spin R):
 fixesAll good k ↔ (∀q,k q=1) ∨ (∀q,k q=minusOne):=by
 constructor
 · intro h;obtain ⟨base,rest⟩:=signs_everywhere good d p a b nonab k h
   have pick (q:P):k q=k p:=rest q (Classical.choice (reachable q))
   cases base with
   | inl id=>exact Or.inl (fun q=>(pick q).trans id)
   | inr neg=>exact Or.inr (fun q=>(pick q).trans neg)
 · rintro (h|h)
   · intro u v r;rw [h u,h v,unitL,unitR]
   · intro u v r;rw [h u,h v]
     exact central_comm d ((signed_center _).2 (Or.inr rfl)) _
#print axioms signs_everywhere
#print axioms full_little
end LQG.Kinematics.AnalyticMesh.AtlasGeom.CompactConnection
