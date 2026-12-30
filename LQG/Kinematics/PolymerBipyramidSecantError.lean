import LQG.Kinematics.PolymerBipyramidGermStabilizer
/-! Quantitative first-jet sign: the cubic determinant of three true
image secants cannot have the wrong sign if their normalized vectors
approach a proper first derivative. Componentwise, no smoothness of the
ambient map outside a neighborhood is needed. -/
namespace LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Stabilizer.Jet
open Lean.Grind Tetra
variable {R:Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def box (r x:R):Prop:= -r≤x ∧ x≤r
structure cube (r:R)(p:V R):Prop where
 x:box r p.x
 y:box r p.y
 z:box r p.z
theorem box_mul {r u s v:R}(h:box r u)(w:box s v):box (r*s) (u*v):=by
 have a:0≤r+u:=by unfold box at h;grind
 have b:0≤r-u:=by unfold box at h;grind
 have c:0≤s+v:=by unfold box at w;grind
 have d:0≤s-v:=by unfold box at w;grind
 have p:=OrderedRing.mul_nonneg a c;have q:=OrderedRing.mul_nonneg b d
 have m:=OrderedRing.mul_nonneg a d;have n:=OrderedRing.mul_nonneg b c
 unfold box;grind
theorem det_box (r s t:R)(a b c:V R)(h:cube r a)(j:cube s b)(k:cube t c):
 box (6*r*s*t) (det a b c):=by
 have p:=box_mul (box_mul h.x j.y) k.z;have q:=box_mul (box_mul h.x j.z) k.y
 have u:=box_mul (box_mul h.y j.x) k.z;have v:=box_mul (box_mul h.y j.z) k.x
 have f:=box_mul (box_mul h.z j.x) k.y;have g:=box_mul (box_mul h.z j.y) k.x
 dsimp [box,det,cross,dot] at *;grind
theorem cube_up {r t:R}{a:V R}(h:cube r a)(p:r≤t):cube t a:=by
 rcases h with ⟨x,y,z⟩;constructor <;> unfold box at * <;> grind
theorem cube_add {r t:R}{a b:V R}(ha:cube r a)(hb:cube t b):cube (r+t) (add a b):=by
 rcases ha with ⟨x,y,z⟩;rcases hb with ⟨u,v,w⟩
 constructor <;> dsimp [box,add] at * <;> grind
theorem stable (M e:R)(le1:e≤1)(a b c x y z:V R)
 (ha:cube M a)(hb:cube M b)(hc:cube M c)(hx:cube e x)(hy:cube e y)(hz:cube e z):
 box (18*(M+1)*(M+1)*e) (det (add a x) (add b y) (add c z)-det a b c):=by
 have ua:=cube_up ha (show M≤M+1 by grind)
 have ub:=cube_up hb (show M≤M+1 by grind)
 have vb:=cube_up (cube_add hb hy) (show M+e≤M+1 by grind)
 have vc:=cube_up (cube_add hc hz) (show M+e≤M+1 by grind)
 have p:=det_box _ _ _ _ _ _ hx vb vc
 have q:=det_box _ _ _ _ _ _ ua hy vc
 have r:=det_box _ _ _ _ _ _ ua ub hz
 have h:det (add a x) (add b y) (add c z)-det a b c=
   det x (add b y) (add c z)+det a y (add c z)+det a b z:=by dsimp [det,add,dot,cross];grind
 rw [h];dsimp [box] at p q r ⊢;grind
#print axioms stable
end LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Stabilizer.Jet
