import LQG.Kinematics.AnalyticMeshPrivatePulseSurgery
/-! Square roots used for actual puncture rotations over any complete ordered
coefficient field. In particular do not assume power-surjectivity on the
rationals or posit a covering map for SU(2). -/
namespace LQG.Kinematics.AnalyticMesh
open Lean.Grind
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
theorem square_cont (b:R)(bp:0<b):relContinuous (fun x=>x*x) 0 b:=by
 intro x hx e ep
 let c:=2*b+1
 have cp:0<c:=by dsimp [c];grind
 have ci:c*c⁻¹=1:=Field.mul_inv_cancel (by grind)
 let d:=e*c⁻¹
 have dp:0<d:=OrderedRing.mul_pos ep (Field.IsOrdered.inv_pos_iff.mpr cp)
 have ed:e=d*c:=by dsimp [d];grind
 refine ⟨d,dp,?_⟩;intro y hy scope
 have low:=scope.1;have high:=scope.2
 have xp:=hx.1;have yp:=hy.1;have xb:=hx.2;have yb:=hy.2
 have z:=OrderedRing.mul_pos dp (show 0<c-(x+y) by dsimp [c];grind)
 have k:=OrderedRing.mul_nonneg (show 0≤d-(y-x) by grind) (show 0≤x+y by grind)
 have j:=OrderedRing.mul_nonneg (show 0≤d-(x-y) by grind) (show 0≤x+y by grind)
 constructor <;> grind
theorem field_pos_root (complete:orderComplete R)(s:R)(sp:0<s):∃u:R,0<u ∧ u*u=s:=by
 let b:=s+1
 have bp:0<b:=by dsimp [b];grind
 have bound:s<b*b:=by have z:=OrderedRing.sq_nonneg (a:=s);dsimp [b];grind
 obtain ⟨u,hu,eq⟩:=intermediate complete (fun x:R=>x*x) (square_cont b bp)
   (show (0:R)≤0 by grind) (show 0≤b by grind) (show b≤b by grind) (show 0*0<s by grind) bound
 exact ⟨u,by have h:=hu.1;by_cases z:u=0;subst u;grind;grind,eq⟩
#print axioms field_pos_root
end LQG.Kinematics.AnalyticMesh
