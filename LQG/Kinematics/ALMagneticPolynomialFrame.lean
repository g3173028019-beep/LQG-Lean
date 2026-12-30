import LQG.Kinematics.WilsonFrameRank
/-! The smooth two-loop spin-1 Gauss fields Im U, Im V, Im U×Im V
span every color almost surely, but only after division by the
actual Wilson discriminant can they be a uniform basis. These
cofactors are actual finite holonomy polynomials, not assumed matrix
inverses. -/
namespace LQG.Kinematics.PetalOrientation.PolynomialFrame
open Lean.Grind
variable {R:Type}[CommRing R]
def orient (u v:V R):V R:=u.cross v
def deficit (u v:V R):R:=(orient u v).dot (orient u v)
def mix (u v:V R)(r s t:R):V R:=((u.scale r).plus (v.scale s)).plus ((orient u v).scale t)
def c1 (u v x:V R):R:=x.dot (v.cross (orient u v))
def c2 (u v x:V R):R:=x.dot ((orient u v).cross u)
def c3 (u v x:V R):R:=x.dot (orient u v)
theorem actual_det (u v:V R):V.vol u v (orient u v)=deficit u v:=by
 dsimp [V.dot,V.cross,V.vol,orient,deficit];grind
theorem reconstructed (u v x:V R):mix u v (c1 u v x) (c2 u v x) (c3 u v x)=x.scale (deficit u v):=by
 apply V.ext <;> dsimp [c1,c2,c3,mix,orient,deficit,V.scale,V.plus,V.cross,V.dot] <;> grind
theorem minors (u v:V R)(r s t:R):
 c1 u v (mix u v r s t)=r*deficit u v ∧ c2 u v (mix u v r s t)=s*deficit u v ∧
 c3 u v (mix u v r s t)=t*deficit u v:=by
 dsimp [c1,c2,c3,mix,orient,deficit,V.scale,V.plus,V.cross,V.dot];grind
theorem normal_coeff (u v:V R)(r s t L:R)(got:mix u v r s t=(orient u v).scale L):
 (t-L)*deficit u v=0:=by
 have k:=congrArg (c3 u v) got
 rw [(minors u v r s t).2.2] at k;dsimp only [c3] at k;rw [V.dot_scale] at k
 change t*deficit u v=L*deficit u v at k;grind
theorem wilson_deficit (U Vv:Q R)(n:U.norm=1)(m:Vv.norm=1):
 let x:=U.tr;let y:=Vv.tr;let z:=(U.prod Vv).tr
 4*deficit U.v Vv.v=4-x*x-y*y-z*z+x*y*z:=by
 dsimp only [deficit,orient,Q.tr,Q.prod,Q.norm] at *
 rw [V.cross_gram,V.dot_comm Vv.v U.v];grind
#print axioms reconstructed
#print axioms normal_coeff
#print axioms wilson_deficit
end LQG.Kinematics.PetalOrientation.PolynomialFrame
