import LQG.Kinematics.PolymerBipyramidBoundaryPorts
/-! A genuine open area-measuring two-surface in the material
reference geometry: z=s² in the *interior* of the physical ball,
1/3 < s² < 1. The straight limbs lie on its excluded boundary.
Exactly three spin-one return limbs pierce it transversely; none
of the original graph, its dual ports or its internal link do. -/
namespace LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage
open Lean.Grind Tetra
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def slice (s:R)(p:V R):Prop:=p.z=s*s ∧ ∀k n,linearFacet k n p<1
def upBond:Bond5→Bool | .an|.bn|.cn=>true | _=>false
def northBonds:List Bond5:=[.an,.bn,.cn]
theorem north_class (e:Bond5):e∈northBonds ↔ upBond e=true:=by cases e <;> decide
theorem no_straight (s t:R)(e:Bond5):¬slice s (arc e 0 t):=by
 intro h;have q:=h.2 (face e).1 (face e).2;rw [boundary] at q;grind
theorem height_root (t s:R)(lo:0≤t)(pos:0<s)(h:t*t=s*s):t=s:=by
 have m:=Field.mul_inv_cancel (show t+s≠0 by grind)
 have k:(t-s)*(t+s)=0:=by grind
 grind
theorem cap_height (e:Bond5)(t s:R)(lo:0≤t)(pos:0<s):
 (arc e 1 t).z=s*s ↔ upBond e=true ∧ t=s:=by
 have pp:=OrderedRing.mul_pos pos pos
 have nn:=OrderedRing.mul_nonneg lo lo
 cases e <;> dsimp [arc,cone,tips,vertex,scale,add,α,β,upBond] <;>
   first | (constructor <;> grind) | (constructor;intro h;exact ⟨rfl,height_root t s lo pos (by grind)⟩;rintro ⟨_,rfl⟩;grind)
theorem punctures (e:Bond5)(s t:R)(lo:0≤t)(sp:0<s)(su:s<1):
 slice s (arc e 1 t) ↔ e∈northBonds ∧ t=s:=by
 constructor
 · intro h;have p:=(cap_height e t s lo sp).mp h.1;exact ⟨(north_class e).mpr p.1,p.2⟩
 · rintro ⟨n,rfl⟩
   exact ⟨(cap_height e t t lo sp).mpr ⟨(north_class e).mp n,rfl⟩,
     fun k n=>interior e k n 1 t (by grind) (by grind) sp su⟩
theorem oriented_crossing (e:Bond5)(n:e∈northBonds)(s t:R):
 (arc e 1 t).z-(arc e 1 s).z=(t-s)*(t+s):=by
 cases e <;> first | (dsimp [northBonds] at n;contradiction) | (dsimp [arc,cone,α,β,vertex,scale,add,tips];grind)
theorem distinct_crossings (e f:Bond5)(s:R)(sp:0<s)(su:s<1)
 (h:arc e 1 s=arc f 1 s):e=f:=by
 obtain ⟨a,b,_⟩:=positive 1 s (by grind) (by grind) sp su;exact distinct_cones e f _ _ _ _ a b a b h
theorem leg_below (s:Side)(n:Bool)(t:R)(lo:0≤t)(hi:t≤1):(leg s n t).z≤third R:=by
 have h:=scales (R:=R)
 have delta:=OrderedRing.mul_nonneg (show 0≤1-t by grind) (show 0≤third R-fourth R by grind)
 have d:=OrderedRing.mul_nonneg lo (show 0≤third R-fourth R by grind)
 cases s <;> cases n <;> dsimp [leg,segment,terminal,nodePos,sign,add,scale] <;> grind
theorem spine_below (t:R)(lo:0≤t)(hi:t≤1):(segment (nodePos true) (nodePos false) t).z≤third R:=by
 have h:=scales (R:=R);have d:=OrderedRing.mul_nonneg lo (show 0≤fourth R by grind)
 dsimp [segment,nodePos,sign,add,scale];grind
theorem no_old_graph (s:R)(high:third R<s*s)(t:R)(lo:0≤t)(hi:t≤1):
 (∀k n,¬slice s (leg k n t)) ∧ ¬slice s (segment (nodePos true) (nodePos false) t):=by
 constructor
 · intro k n H;have b:=leg_below k n t lo hi;have z:=H.1;grind
 · intro H;have b:=spine_below t lo hi;have z:=H.1;grind
#print axioms no_straight
#print axioms punctures
#print axioms distinct_crossings
#print axioms no_old_graph
end LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage
