import LQG.Kinematics.FourContactExactVertexAction
/-! Start with spatial F and its inverse preserving the two carrier
sets. Both the map on phases and the permutation of the four shared
positions are *derived*, not prescribed. The phase map has a global
explicit coordinate formula (inverse winding z·conj(w)) for the IVT
check. No ambient analytic continuation or orientation-preserving-only
restriction is used in the vertex-image classification. -/
namespace LQG.Kinematics.Trefoil.TorusKnot.Intersection.Four.Arcs
open Lean.Grind ClosedCarrier ClosedCarrier.Laws DeckStabilizer
universe u
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
variable {l r:R} (h:Radii l r)
include h in
theorem on_mark (j:Mark):location l r j=spacePoint A l r (phase j):=(four_sites h j).symm
include h in
theorem location_inj {j k:Mark} (e:location l r j=location l r k):j=k:=by
  rw [on_mark h,on_mark h] at e;exact distinct (Subtype.ext (actual_injective h A e))
def readPhase (l r:R) (p:Space R):Z R:=
  let v:=Trefoil.decode l r p
  v.1.mul v.2.bar
include h in
theorem readback (p:Phase R):readPhase l r (spacePoint A l r p)=p.val:=by
  unfold readPhase;rw [first_curve,decoded h]
  exact congrArg Subtype.val (left_inverse p)
variable (F:Space R→Space R) (kp:keeps l r F)
include h kp in
theorem remains (p:Phase R):∃x:Phase R,spacePoint A l r x=F (spacePoint A l r p):=by
  apply (true_image h A _).mp;apply (zero_eq ..).mp
  exact kp false _ ((zero_eq ..).mpr ((true_image h A _).mpr ⟨p,rfl⟩))
noncomputable def inducedPhase (p:Phase R):Phase R:=Classical.choose (remains h F kp p)
theorem phase_at (p:Phase R):spacePoint A l r (inducedPhase h F kp p)=F (spacePoint A l r p):=
  Classical.choose_spec (remains h F kp p)
theorem computed (p:Phase R):(inducedPhase h F kp p).val=readPhase l r (F (spacePoint A l r p)):=by
  rw [←phase_at h F kp,readback h]
theorem phase_inj (inj:∀x y,F x=F y→x=y) (x y:Phase R) (eq:inducedPhase h F kp x=inducedPhase h F kp y):x=y:=by
  have same:=congrArg (spacePoint A l r) eq;rw [phase_at,phase_at] at same;exact actual_injective h A (inj _ _ same)
include h kp in
theorem remain_mark (j:Mark):∃k,F (location l r j)=location l r k:=by
  have p:equation A l r (location l r j)=0 ∧ equation B l r (location l r j)=0:=(true_vertices h _).mpr ⟨j,rfl⟩
  exact (true_vertices h _).mp ⟨kp false _ p.1,kp true _ p.2⟩
noncomputable def actionOn (j:Mark):Mark:=Classical.choose (remain_mark h F kp j)
theorem point_at (j:Mark):F (location l r j)=location l r (actionOn h F kp j):=Classical.choose_spec (remain_mark h F kp j)
theorem read_mark (j:Mark):inducedPhase h F kp (phase j)=phase (actionOn h F kp j):=by
  apply actual_injective h A;rw [phase_at h F kp,←on_mark h,point_at h F kp j,on_mark h]
theorem opposite_order_on_second (j:Mark):spacePoint B l r (phase (DeckStabilizer.decode (-(encode j))))=location l r j:=by
  have two (x:Phase R):deckPower x 2=x*x:=by change x*(x*1)=_;rw [unitR]
  change project (Z.scale l (deckPower (phase (R:=R) (DeckStabilizer.decode (-(encode j)))) 1).val,Z.scale r (deckPower (phase (R:=R) (DeckStabilizer.decode (-(encode j)))) 2).val)=_
  rw [power_one,two]
  have inv:(1:R)⁻¹=1:=by have q:=Field.mul_inv_cancel (a:=(1:R)) (by grind);grind
  cases j <;> (first | change project (Z.scale l (axes .E),Z.scale r ((axes .E).mul (axes .E)))=_
                      | change project (Z.scale l (axes .S),Z.scale r ((axes .S).mul (axes .S)))=_
                      | change project (Z.scale l (axes .W),Z.scale r ((axes .W).mul (axes .W)))=_
                      | change project (Z.scale l (axes .N),Z.scale r ((axes .N).mul (axes .N)))=_)
          <;> apply Prod.ext <;> (first | apply Prod.ext | skip) <;> dsimp [project,Z.mul,Z.scale,axes,location] <;> grind
theorem actual_image (G:Space R→Space R) (kg:keeps l r G) (lf:∀p,G (F p)=p) (rt:∀p,F (G p)=p)
    (iv:IV (inducedPhase h F kp)):
    (∃s:Sense,actionOn h F kp=image s (actionOn h F kp .E)) ∧ realized l r (actionOn h F kp):=by
  apply physical_upper h (inducedPhase h F kp) (phase_inj h F kp (fun x y e=>(lf x).symm.trans ((congrArg G e).trans (lf y)))) iv
  · intro k;refine ⟨actionOn h G kg k,?_⟩;apply location_inj h
    rw [←point_at h F kp,←point_at h G kg,rt]
  · exact read_mark h F kp
#print axioms computed
#print axioms opposite_order_on_second
#print axioms actual_image
end LQG.Kinematics.Trefoil.TorusKnot.Intersection.Four.Arcs
