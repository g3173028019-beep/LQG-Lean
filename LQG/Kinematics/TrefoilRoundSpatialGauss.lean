import LQG.Kinematics.TrefoilFluxMonodromy
import LQG.Kinematics.UnseenLensHolonomy
/-! A mixed graph whose two closed carriers are geometrically different:
the stereographic (3,2) knot and the round unit circle in the xz-plane.
They meet exactly at (+l,0,r) and (-l,0,r), not at six plane hits.
The full spatial Gauss quotient for every phase and winding on the union
is three unrestricted group elements modulo a single conjugation. -/
namespace LQG.Kinematics.Trefoil.RoundJoin
universe u v
open Lean.Grind ClosedCarrier.Gluing ClosedCarrier.Gluing.Lens
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def circular (p:Phase R):Space R:=(p.val.re,0,p.val.im)
def poles (neg:Bool):Phase R:=⟨⟨if neg then -1 else 1,0⟩,by cases neg <;> dsimp [Z.norm] <;> grind⟩
def meeting (l r:R) (neg:Bool):Space R:=(if neg then -l else l,0,r)
def qphase {l r:R} (h:Radii l r) (neg:Bool):Phase R:=⟨⟨if neg then -l else l,r⟩,by
  have n:=h.sphere;cases neg <;> dsimp [Z.norm] <;> grind⟩
theorem knot_meets (l r:R) (neg:Bool):knot l r (poles neg)=meeting l r neg:=by
  have w:(square (poles (R:=R) neg)).val=⟨1,0⟩:=by
    change (poles neg).val.mul (poles neg).val=_
    cases neg <;> apply Z.ext <;> dsimp [poles,Z.mul] <;> grind
  have z:(cube (poles (R:=R) neg)).val=⟨if neg then -1 else 1,0⟩:=by
    change ((square (poles neg)).val).mul (poles neg).val=_
    rw [w];cases neg <;> apply Z.ext <;> dsimp [poles,Z.mul] <;> grind
  dsimp only [knot,project,lift,Z.scale];rw [w,z]
  have iv:=Field.mul_inv_cancel (a:=(1:R)) (by grind)
  rw [show 1-r*(0:R)=1 by grind];cases neg <;> dsimp [meeting] <;> apply Prod.ext <;>
    first | apply Prod.ext <;> dsimp <;> grind | dsimp <;> grind
theorem no_more {l r:R} (h:Radii l r) (t:Phase R) (q:Phase R) (e:knot l r t=circular q):
    (t=poles false ∧ q=qphase h false) ∨ (t=poles true ∧ q=qphase h true):=by
  have ym:(knot l r t).2.1=0:=congrArg (fun p:Space R=>p.2.1) e
  have n:spatialNorm (knot l r t)=1:=by
    rw [e];have v:=q.property;dsimp [circular,spatialNorm,Z.norm] at *;grind
  have back:=congrArg (fun v:SpherePair R=>v.2.im) (spatial_read h t)
  change (den (knot l r t))⁻¹*(spatialNorm (knot l r t)-1)=r*(square t).val.im at back
  rw [n] at back
  have cube0:=(hits_plane h t).mp ym;rw [actual_cube] at cube0
  have s:(square t).val.im=2*t.val.re*t.val.im:=by change (t.val.mul t.val).im=_;dsimp [Z.mul];grind
  rw [s] at back
  have b:t.val.im=0:=by
    by_cases z:t.val.im=0;exact z
    have i:=Field.mul_inv_cancel z;have j:=Field.mul_inv_cancel (a:=r) (by have p:=h.right;grind)
    have ab:t.val.re*t.val.im=0:=by grind
    have az:t.val.re=0:=by grind
    grind
  have nq:=t.property;dsimp [Z.norm] at nq
  have signs:t.val.re=1 ∨ t.val.re= -1:=by
    by_cases yes:t.val.re=1;exact .inl yes
    have iv:=Field.mul_inv_cancel (a:=t.val.re-1) (fun bad=>yes (by grind));right;grind
  have unique {neg:Bool} (v:t=poles neg):q=qphase h neg:=by
    rw [v,knot_meets] at e
    exact Subtype.ext (Z.ext (congrArg Prod.fst e.symm) (congrArg (fun p:Space R=>p.2.2) e.symm))
  rcases signs with east|west
  · have v:t=poles false:=Subtype.ext (Z.ext east b);exact .inl ⟨v,unique v⟩
  · have v:t=poles true:=Subtype.ext (Z.ext west b);exact .inr ⟨v,unique v⟩
def graph (l r:R):Atlas Bool (Space R):=⟨fun _=>Phase R,fun i=>if i then circular else knot l r⟩
def loc {l r:R} (h:Radii l r) (pole i:Bool):(graph l r).Phase i:=if i then qphase h pole else poles pole
def exact_meet {l r:R} (h:Radii l r):MeetsTwice (graph l r) where
  u:=loc h false
  v:=loc h true
  private_point i a b e:=by
    cases i with
    | false=>exact embedded h e
    | true=>exact Subtype.ext (Z.ext (congrArg Prod.fst e) (congrArg (fun p:Space R=>p.2.2) e))
  shared_u:=knot_meets l r false
  shared_v:=knot_meets l r true
  distinct:=by
    intro e
    change knot l r (poles false)=knot l r (poles true) at e
    have eq:=congrArg (fun t:Phase R=>t.val.re) (embedded h e);change (1:R)= -1 at eq;grind
  no_other:=no_more h
theorem actual_orbits {l r:R} (h:Radii l r) {G:Type v} [One G] [Mul G] [Inv G] [ClosedCarrier.Laws G]
    (A B:Fields (G:=G) (graph l r)):Spatial (graph l r) A B ↔
    ∃g:G,∀q,((exact_meet h).sample B).based q=g*((exact_meet h).sample A).based q*g⁻¹:=
  (exact_meet h).whole_quotient A B
#print axioms no_more
#print axioms exact_meet
#print axioms actual_orbits
end LQG.Kinematics.Trefoil.RoundJoin
