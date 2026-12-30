import LQG.Kinematics.AnalyticMeshRealRoot
/-! Prescribe *any* actual unit-quaternion insertion u at a genuine
crossing. Even u=-1 is attainable. There is no factor-of-two or
baseline-sign restriction in the double half-edge convention. -/
namespace LQG.Kinematics.AnalyticMesh
open Lean.Grind PetalOrientation
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def qScale (k:R)(q:Q R):Q R:=⟨k*q.s,V.scale k q.v⟩
theorem q_scale_pair (a b:R)(q:Q R):qScale a (qScale b q)=qScale (a*b) q:=by
 apply Q.ext <;> dsimp [qScale,V.scale] <;> grind
theorem q_scale_identity (q:Q R):qScale 1 q=q:=by apply Q.ext <;> dsimp [qScale,V.scale] <;> grind
theorem q_scale_norm (a:R)(q:Q R):(qScale a q).norm=(a*a)*q.norm:=by dsimp [Q.norm,qScale,V.scale,V.dot];grind
theorem q_scale_square (a:R)(q:Q R):(qScale a q).prod (qScale a q)=qScale (a*a) (q.prod q):=by
 apply Q.ext <;> dsimp [qScale,Q.prod,V.scale,V.dot,V.plus,V.cross] <;> grind
theorem spin_half (complete:orderComplete R)(q:Spin R):∃k:Spin R,k*k=q ∧ 0≤k.val.s:=by
 obtain ⟨⟨s,⟨x,y,z⟩⟩,u⟩:=q
 change s*s+(x*x+y*y+z*z)=1 at u
 have sq (a:R):0≤a*a:=by have j:=OrderedRing.sq_nonneg (a:=a);grind
 have xx:=sq x;have yy:=sq y;have zz:=sq z
 have min: -1≤s:=by
   by_cases h:-1≤s;exact h
   have k:=OrderedRing.mul_pos (show 0< -1-s by grind) (show 0<1-s by grind);grind
 by_cases anti:s= -1
 · have nz (a:R)(h:a*a=0):a=0:=by
     by_cases p:a=0;exact p
     have i:=Field.mul_inv_cancel p;have e:=congrArg (fun b:R=>b*a⁻¹) h;grind
   have X:=nz x (by grind);have Y:=nz y (by grind);have Z:=nz z (by grind)
   subst s;subst x;subst y;subst z
   let k:Spin R:=⟨⟨0,⟨1,0,0⟩⟩,by dsimp [Q.norm,V.dot];grind⟩
   refine ⟨k,?_,by dsimp [k];grind⟩
   apply Subtype.ext;change (k.val.prod k.val)=_;apply Q.ext <;> dsimp [k,Q.prod,V.dot,V.cross,V.plus,V.scale] <;> grind
 · let P:Q R:=⟨s,⟨x,y,z⟩⟩
   let J:Q R:=⟨1+s,⟨x,y,z⟩⟩
   let n:R:=2+2*s
   have np:0<n:=by dsimp [n];grind
   have norm:J.norm=n:=by dsimp [n,J,Q.norm,V.dot];grind
   have square:J.prod J=qScale n P:=by apply Q.ext <;> dsimp [J,P,n,qScale,Q.prod,V.dot,V.scale,V.plus,V.cross] <;> grind
   obtain ⟨d,dp,dr⟩:=field_pos_root complete n np
   have di:d*d⁻¹=1:=Field.mul_inv_cancel (by grind)
   have unit:(d⁻¹*d⁻¹)*n=1:=by rw [←dr];grind
   let k:Spin R:=⟨qScale d⁻¹ J,by rw [q_scale_norm,norm,unit]⟩
   refine ⟨k,?_,?_⟩
   · apply Subtype.ext;change (qScale d⁻¹ J).prod (qScale d⁻¹ J)=P
     rw [q_scale_square,square,q_scale_pair,unit,q_scale_identity]
   · change 0≤d⁻¹*(1+s);exact OrderedRing.mul_nonneg (by have v:=Field.IsOrdered.inv_pos_iff.mpr dp;grind) (by grind)
#print axioms spin_half
end LQG.Kinematics.AnalyticMesh
