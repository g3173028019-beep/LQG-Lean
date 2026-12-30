import LQG.Kinematics.PolymerBipyramidAnalyticDigons
import LQG.Kinematics.PolymerBipyramidRiggedDetector
/-! One true edge of each Wilson reference loop is precisely on the
physical three-ball boundary; its analytic return is strictly inside.
This keeps the incidence argument valid for every boundary-preserving
spatial map, not just a preassigned coordinate mesh. -/
namespace LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage
open Lean.Grind Tetra
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
inductive Side | missA | missB | missC deriving DecidableEq
def linearFacet (k:Side)(n:Bool)(p:V R):R:=
 (match k with | .missA=> -2*p.x+p.y | .missB=>p.x-2*p.y | .missC=>p.x+p.y)+(if n then p.z else -p.z)
theorem convex (p:Site)(k:Side)(n:Bool):linearFacet k n (vertex p:V R)≤1:=by
 cases p <;> cases k <;> cases n <;> dsimp [linearFacet,vertex] <;> grind
theorem face_linear (k:Side)(n:Bool)(e:Bond5)(a b:R):
 linearFacet k n (cone e a b)=a*linearFacet k n (vertex (tips e).1)+b*linearFacet k n (vertex (tips e).2):=by
 cases k <;> cases n <;> dsimp [linearFacet,cone,add,scale] <;> grind
def face:Bond5→Side×Bool
 | .ab=>(.missC,true) | .ac=>(.missB,true) | .bc=>(.missA,true)
 | .an=>(.missB,true) | .bn=>(.missC,true) | .cn=>(.missA,true)
 | .as_=>(.missB,false) | .bs=>(.missC,false) | .cs=>(.missA,false)
theorem boundary (e:Bond5)(t:R):linearFacet (face e).1 (face e).2 (arc e 0 t)=1:=by
 cases e <;> dsimp [linearFacet,face,arc,cone,α,β,tips,vertex,add,scale] <;> grind
theorem interior (e:Bond5)(k:Side)(n:Bool)(δ t:R)(hδ:0<δ)(up:δ≤1)(t0:0<t)(t1:t<1):
 linearFacet k n (arc e δ t)<1:=by
 obtain ⟨ha,hb,hs⟩:=positive δ t hδ up t0 t1
 have u:=OrderedRing.mul_nonneg (show 0≤α δ t by grind) (show 0≤1-linearFacet k n (vertex (tips e).1:V R) by
   have h:=convex (R:=R) (tips e).1 k n;grind)
 have v:=OrderedRing.mul_nonneg (show 0≤β δ t by grind) (show 0≤1-linearFacet k n (vertex (tips e).2:V R) by
   have h:=convex (R:=R) (tips e).2 k n;grind)
 unfold arc;rw [face_linear];grind
/-- No interior return can contain a subarc of a straight dual edge:
its three-point projected determinant is strictly nonzero on distinct
parameters (u,v are independent in every actual cone). -/
theorem bowed (δ t u v:R):
 (α δ u-α δ t)*(β δ v-β δ t)-(α δ v-α δ t)*(β δ u-β δ t)=
 -2*δ*(u-t)*(v-t)*(v-u):=by dsimp [α,β];grind
def orientedArc (i:Orient)(δ t:R):V R:=add (scale (α δ t) (vertex (fstpt i))) (scale (β δ t) (vertex (sndpt i)))
theorem reverse_parameter (e:Bond5)(δ t:R):orientedArc (e,true) δ t=arc e δ (1-t):=by
 apply V.ext <;> dsimp [orientedArc,arc,cone,α,β,fstpt,sndpt,add,scale] <;> grind
theorem equivariant (i:Orient)(δ t:R):
 rotate (orientedArc i δ t)=orientedArc (rd i) δ t ∧ flip (orientedArc i δ t)=orientedArc (fd i) δ t:=by
 unfold orientedArc;rw [(rotate_ends i).1,(rotate_ends i).2,(flip_ends i).1,(flip_ends i).2]
 rw [←(anchored (R:=R) (fstpt i)).1,←(anchored (R:=R) (sndpt i)).1,
     ←(anchored (R:=R) (fstpt i)).2,←(anchored (R:=R) (sndpt i)).2]
 constructor <;> apply V.ext <;> dsimp [rotate,flip,scale,add] <;> grind
#print axioms interior
#print axioms bowed
#print axioms equivariant
end LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage
