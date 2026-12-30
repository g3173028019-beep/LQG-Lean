import LQG.Kinematics.PolymerWilsonMarkedOrbit
import LQG.Kinematics.PolymerWilsonSeparatingMembrane
/-! A missing reference incidence exposes an *open* private subarc,
not merely a single zero-measure point. Finite compact graph supports
are closed; a concrete Lipschitz estimate for the polynomial return
turns a disjoint ball about a scalar mark into a subedge Haar variable. -/
namespace LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Rods
open Lean.Grind Tetra Stabilizer.Jet
open LQG.Kinematics.PetalOrientation.WilsonReference
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def closedSupport (K:V R→Prop):Prop:=∀x,¬K x→∃r:R,0<r ∧ ∀y,cube r (minusV y x)→¬K y
theorem coeff_bounds (δ t u r:R)(d0:0≤δ)(d1:δ≤1)(t0:0≤t)(t1:t≤1)(u0:0≤u)(u1:u≤1)
 (b:box r (u-t)):
 box (2*r) (α δ u-α δ t) ∧ box (2*r) (β δ u-β δ t):=by
 have m:=OrderedRing.mul_nonneg d0 (show 0≤u+t by grind)
 have n:=OrderedRing.mul_nonneg d0 (show 0≤2-u-t by grind)
 have a:box 2 (-1-δ+δ*(u+t)):=by unfold box;grind
 have c:box 2 (1-δ+δ*(u+t)):=by unfold box;grind
 have p:=box_mul b a;have q:=box_mul b c;dsimp [box,α,β] at p q ⊢;grind
theorem along_bound (p:Tip)(b:Bool)(t u r:R)(h:box r (u-t))(t0:0≤t)(t1:t≤1)(u0:0≤u)(u1:u≤1):
 cube (2*r) (minusV (arc (Flux.north p) (bow R b) u) (arc (Flux.north p) (bow R b) t)):=by
 have w:=windows (R:=R) b
 obtain ⟨a,c⟩:=coeff_bounds (bow R b) t u r (by grind) w.2.1 t0 t1 u0 u1 h
 cases p <;> constructor <;>
  dsimp [minusV,arc,cone,Flux.north,tips,vertex,scale,add,box] at a c ⊢ <;> grind
theorem small_subarc (K:V R→Prop)(closed:closedSupport K)(k:Tag)(absent:¬K (mark k)):
 ∃r:R,0<r ∧ 0<time R-r ∧ time R+r<1 ∧
   ∀t,time R-r<t→t<time R+r→¬K (arc (Flux.north k.1) (bow R k.2) t):=by
 obtain ⟨d,dp,clear⟩:=closed (mark k) absent
 have w:=windows (R:=R) k.2
 obtain ⟨e,ep,ed,eu⟩:=Membrane.smaller d (1-time R) dp (by grind)
 obtain ⟨b,bp,be,bt⟩:=Membrane.smaller e (time R) ep w.2.2.1
 let r:=b*(2:R)⁻¹
 have h:=Field.mul_inv_cancel (show (2:R)≠0 by grind)
 have rp:0<r:=OrderedRing.mul_pos bp (Field.IsOrdered.inv_pos_iff.mpr (by grind))
 have rr:2*r=b:=by dsimp [r];grind
 refine ⟨r,rp,by grind,by grind,?_⟩;intro t lo hi
 apply clear
 have h:=along_bound k.1 k.2 (time R) t r (by unfold box;grind) (by grind) (by grind) (by grind) (by grind)
 constructor <;> first |
  (have a:=h.x;dsimp [mark,box] at a ⊢;grind) |
  (have a:=h.y;dsimp [mark,box] at a ⊢;grind) |
  (have a:=h.z;dsimp [mark,box] at a ⊢;grind)
#print axioms along_bound
#print axioms small_subarc
end LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Rods
