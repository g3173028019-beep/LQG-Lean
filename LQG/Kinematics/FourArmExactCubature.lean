import LQG.Kinematics.FourArmOrientedWilson
import LQG.Kinematics.UnresolvedWilsonTwirlRotors
/-! Exact pointwise cubature for the orientation-odd four-arm Wilson
observable. The four genuine left translates x,ix,jx,kx of EVERY
unit quaternion form an orthonormal frame of ℝ⁴. Three independent
translations suffice for the three relative arms; no Haar distribution
of a vector's axis is assumed. The result is a finite identity which
can then be integrated against normalized product Haar. -/
namespace LQG.Kinematics.PetalOrientation.ArmReflection.Cubature
universe u
open Tetra ClosedCarrier ClosedCarrier.Laws
variable {R:Type u} [Lean.Grind.CommRing R]
def rot (a:Sign) (x:Spin R):Spin R:=(⟨signQ a,sign_unit a⟩:Spin R)*x
def sum64 (f:Spin R→Spin R→Spin R→R) (x y z:Spin R):R:=
  sum4 fun c=>sum4 fun b=>sum4 fun a=>f (rot a x) (rot b y) (rot c z)
def tripleSq (x y z:Spin R):R:=
  V.vol x.val.v y.val.v z.val.v*V.vol x.val.v y.val.v z.val.v
theorem cross_moment (x:Spin R) (v w:V R):
    sum4 (fun a=>(rot a x).val.v.dot v*(rot a x).val.v.dot w)=v.dot w:=by
  have n:=x.property;dsimp only [Q.norm,V.dot] at n
  change sum4 (fun a=>((signQ a).prod x.val).v.dot v*((signQ a).prod x.val).v.dot w)=_
  dsimp [sum4,signQ,Q.eye,V.ex,V.ey,V.ez,Q.prod,V.zero,V.dot,V.plus,V.scale,V.cross]
  grind
theorem radial (x:Spin R):sum4 (fun a=>(rot a x).val.v.dot (rot a x).val.v)=3:=by
  have n:=x.property;dsimp only [Q.norm,V.dot] at n
  change sum4 (fun a=>((signQ a).prod x.val).v.dot ((signQ a).prod x.val).v)=_
  dsimp [sum4,signQ,Q.eye,V.ex,V.ey,V.ez,Q.prod,V.zero,V.dot,V.plus,V.scale,V.cross]
  grind
theorem sum_const (r:R):sum4 (fun _=>r)=4*r:=by unfold sum4;grind
theorem sum_scale (t:R) (f:Sign→R):sum4 (fun a=>t*f a)=t*sum4 f:=by unfold sum4;grind
theorem sum_sub (f g:Sign→R):sum4 (fun a=>f a-g a)=sum4 f-sum4 g:=by unfold sum4;grind
theorem after_two (y:Spin R) (v:V R):
    sum4 (fun b=>((rot b y).val.v.cross v).dot ((rot b y).val.v.cross v))=2*v.dot v:=by
  have point (b:Sign):((rot b y).val.v.cross v).dot ((rot b y).val.v.cross v)=
      (v.dot v)*((rot b y).val.v.dot (rot b y).val.v)-((rot b y).val.v.dot v)*((rot b y).val.v.dot v):=by
    rw [V.cross_gram,V.dot_comm v (rot b y).val.v];grind
  simp only [point]
  rw [sum_sub,sum_scale,radial,cross_moment];grind
theorem oriented_mass (x y z:Spin R):sum64 tripleSq x y z=6:=by
  dsimp only [sum64,tripleSq,V.vol]
  simp only [cross_moment,after_two,sum_scale,radial];grind
theorem scalar_mass (x:Spin R):sum4 (fun a=>(rot a x).val.tr*(rot a x).val.tr)=4:=by
  have n:=x.property;dsimp only [Q.norm,V.dot] at n
  change sum4 (fun a=>((signQ a).prod x.val).tr*((signQ a).prod x.val).tr)=_
  dsimp [sum4,signQ,Q.eye,V.ex,V.ey,V.ez,Q.prod,Q.tr,V.zero,V.dot];grind
#print axioms cross_moment
#print axioms oriented_mass
#print axioms scalar_mass
end LQG.Kinematics.PetalOrientation.ArmReflection.Cubature
