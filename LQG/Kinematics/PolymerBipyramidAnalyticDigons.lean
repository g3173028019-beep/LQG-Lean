import LQG.Kinematics.PolymerBipyramidFrechetAction
/-! Gauge-invariant reference digons must be honest analytic paths. For
each of the nine primal boundary edges use that straight edge and an
independent interior return arc, equivariantly for the entire scaffold. -/
namespace LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage
open Lean.Grind Tetra
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def cone (e:Bond5)(a b:R):V R:=add (scale a (vertex (tips e).1)) (scale b (vertex (tips e).2))
def α (δ t:R):R:=(1-t)-δ*t*(1-t)
def β (δ t:R):R:=t-δ*t*(1-t)
def arc (e:Bond5)(δ t:R):V R:=cone e (α δ t) (β δ t)
theorem indep (e:Bond5)(a b c d:R)(h:cone e a b=cone e c d):a=c ∧ b=d:=by
 have x:=congrArg V.x h;have y:=congrArg V.y h;have z:=congrArg V.z h
 cases e <;> dsimp [cone,tips,vertex,scale,add] at x y z <;> grind
theorem distinct_cones (e f:Bond5)(a b c d:R)(ap:0<a)(bp:0<b)(cp:0<c)(dp:0<d)
 (eq:cone e a b=cone f c d):e=f:=by
 have x:=congrArg V.x eq;have y:=congrArg V.y eq;have z:=congrArg V.z eq
 cases e <;> cases f <;> first | rfl | (dsimp [cone,tips,vertex,scale,add] at x y z;grind)
theorem endpoints (e:Bond5)(δ:R):
 arc e δ 0=vertex (tips e).1 ∧ arc e δ 1=vertex (tips e).2:=by
 constructor <;> apply V.ext <;> dsimp [arc,cone,α,β,add,scale] <;> grind
theorem embedding (e:Bond5)(δ t u:R)(h:arc e δ t=arc e δ u):t=u:=by
 have z:=indep e _ _ _ _ h;dsimp [α,β] at z;grind
theorem positive (δ t:R)(hδ:0<δ)(upper:δ≤1)(a:0<t)(b:t<1):
 0<α δ t ∧ 0<β δ t ∧ α δ t+β δ t<1:=by
 have u:=OrderedRing.mul_nonneg (show 0≤1-δ by grind) (show 0≤t by grind)
 have v:=OrderedRing.mul_nonneg (show 0≤1-δ by grind) (show 0≤1-t by grind)
 have p:=OrderedRing.mul_pos (show 0<1-t by grind) (show 0<1-δ*t by grind)
 have q:=OrderedRing.mul_pos a (show 0<1-δ*(1-t) by grind)
 have k:=OrderedRing.mul_pos (OrderedRing.mul_pos hδ a) (show 0<1-t by grind)
 dsimp [α,β];grind
theorem disjoint_with_boundary (e f:Bond5)(δ t u:R)(hδ:0<δ)(up:δ≤1)(t0:0<t)(t1:t<1)(u0:0<u)(u1:u<1):
 arc e δ t≠arc f 0 u:=by
 intro eq;obtain ⟨a,b,ab⟩:=positive δ t hδ up t0 t1
 have ne:=distinct_cones e f _ _ _ _ a b (show 0<α 0 u by dsimp [α];grind) (show 0<β 0 u by dsimp [β];grind) eq
 subst f;have k:=indep e _ _ _ _ eq;dsimp [α,β] at k ab;grind
#print axioms indep
#print axioms distinct_cones
#print axioms embedding
#print axioms disjoint_with_boundary
end LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage
