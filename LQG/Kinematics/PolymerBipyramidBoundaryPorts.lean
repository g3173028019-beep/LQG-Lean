import LQG.Kinematics.PolymerBipyramidBoundaryCage
/-! The six dual magnetic ports are physical, distinct boundary
terminals, one in the interior of each triangular face. Their legs and
the inter-cell link share no subarc at all with the material Wilson
reference; the private Haar variables of the reference really exist. -/
namespace LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage
open Lean.Grind Tetra
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def third (R:Type) [Field R]:R:=(3:R)⁻¹
def fourth (R:Type) [Field R]:R:=(4:R)⁻¹
def sign (b:Bool)(a:R):R:=if b then a else -a
def nodePos (n:Bool):V R:=⟨0,0,sign n (fourth R)⟩
def terminal (s:Side)(n:Bool):V R:=
 let u:=third R
 match s with | .missA=>⟨-u,0,sign n u⟩ | .missB=>⟨0,-u,sign n u⟩ | .missC=>⟨u,u,sign n u⟩
def segment (x y:V R)(t:R):V R:=add (scale (1-t) x) (scale t y)
def leg (s:Side)(n:Bool)(t:R):V R:=segment (nodePos n) (terminal s n) t
theorem scales:3*third R=1 ∧ 4*fourth R=1 ∧ 0<third R ∧ 0<fourth R:=
 ⟨Field.mul_inv_cancel (by grind),Field.mul_inv_cancel (by grind),Field.IsOrdered.inv_pos_iff.mpr (by grind),Field.IsOrdered.inv_pos_iff.mpr (by grind)⟩
theorem sole_facet (s k:Side)(n m:Bool):
 linearFacet k m (terminal s n:V R)=(if (s=k ∧ n=m) then 1 else linearFacet k m (terminal s n)) ∧
 ((s≠k ∨ n≠m)→linearFacet k m (terminal s n:V R)<1):=by
 have h:=scales (R:=R)
 cases s <;> cases k <;> cases n <;> cases m <;> dsimp [terminal,linearFacet,sign] <;> grind
theorem terminal_faces (s k:Side)(n m:Bool):linearFacet k m (terminal s n:V R)=1 ↔ s=k ∧ n=m:=by
 have h:=sole_facet (R:=R) s k n m
 constructor
 · intro e;by_cases q:s=k ∧ n=m
   · exact q
   · have b:s≠k ∨ n≠m:=by grind
     have no:=h.2 b;grind
 · intro q;rw [if_pos q] at h;exact h.1
theorem node_interior (s:Side)(n m:Bool):linearFacet s m (nodePos n:V R)<1:=by
 have h:=scales (R:=R);cases s <;> cases n <;> cases m <;> dsimp [linearFacet,nodePos,sign] <;> grind
theorem affine (k:Side)(n:Bool)(x y:V R)(t:R):
 linearFacet k n (segment x y t)=(1-t)*linearFacet k n x+t*linearFacet k n y:=by
 cases k <;> cases n <;> dsimp [linearFacet,segment,add,scale] <;> grind
theorem leg_interior (s k:Side)(n m:Bool)(t:R)(lo:0≤t)(hi:t<1):linearFacet k m (leg s n t)<1:=by
 have a:=node_interior (R:=R) k n m
 have b:linearFacet k m (terminal s n:V R)≤1:=by
   by_cases q:s=k ∧ n=m
   · have e:=(terminal_faces (R:=R) s k n m).mpr q;grind
   · have e:=(sole_facet (R:=R) s k n m).2 (by grind);grind
 have one:=OrderedRing.mul_pos (show 0<1-t by grind) (show 0<1-linearFacet k m (nodePos n:V R) by grind)
 have two:=OrderedRing.mul_nonneg lo (show 0≤1-linearFacet k m (terminal s n:V R) by grind)
 unfold leg;rw [affine];grind
theorem leg_digon (s:Side)(n:Bool)(t:R)(lo:0≤t)(hi:t≤1)(e:Bond5)(a b:R)(ap:0<a)(bp:0<b):
 leg s n t ≠ cone e a b:=by
 have h:=scales (R:=R)
 have q:=OrderedRing.mul_nonneg lo (show 0≤third R by grind)
 have z:=OrderedRing.mul_nonneg lo (show 0≤third R-fourth R by grind)
 intro eq;have x:=congrArg V.x eq;have y:=congrArg V.y eq;have zz:=congrArg V.z eq
 cases s <;> cases n <;> cases e <;> dsimp [leg,segment,nodePos,terminal,cone,tips,vertex,scale,add,sign] at x y zz <;> grind
theorem mainlink_digon (t:R)(e:Bond5)(a b:R)(ap:0<a)(bp:0<b):
 segment (nodePos true) (nodePos false) t ≠ cone e a b:=by
 intro eq;have x:=congrArg V.x eq;have y:=congrArg V.y eq
 cases e <;> dsimp [segment,nodePos,cone,tips,vertex,scale,add] at x y <;> grind
def next:Side→Side | .missA=>.missB | .missB=>.missC | .missC=>.missA
def remap:Side→Side | .missA=>.missA | .missB=>.missC | .missC=>.missB
theorem port_symmetry (s:Side)(n:Bool)(t:R):
 rotate (leg s n t)=leg (next s) n t ∧ flip (leg s n t)=leg (remap s) (!n) t:=by
 cases s <;> cases n <;> constructor <;> apply V.ext <;>
  dsimp [rotate,flip,leg,segment,terminal,nodePos,next,remap,sign,scale,add] <;> grind
#print axioms terminal_faces
#print axioms leg_digon
#print axioms mainlink_digon
#print axioms port_symmetry
end LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage
