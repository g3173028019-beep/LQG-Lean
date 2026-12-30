import LQG.Kinematics.PolymerWilsonMarkedCounting
import LQG.Kinematics.PolymerWilsonApexAreaMinimum
/-! All routing/occupation sectors have one common minimizing physical
cap. Its open interior is z=100/289. It hits each occupied original
return at t=10/17 and each replacement at t=8/17, with positive
transverse slope. Thus minimizing cap-by-cap is not being silently
interchanged with taking the expectation of a superposed state. -/
namespace LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Rods
open Lean.Grind Tetra
open LQG.Kinematics.PetalOrientation.WilsonReference
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def scale17 (R:Type)[Field R]:R:=(17:R)⁻¹
def crossing (R:Type)[Field R]:Bool→R | false=>10*scale17 R | true=>8*scale17 R
def chart (p:Tip)(b:Bool)(t:R):V R:=arc (Flux.north p) (bow R b) t
theorem zchart (p:Tip)(b:Bool)(t:R):(chart p b t).z=β (bow R b) t:=by
 cases p <;> dsimp [chart,Flux.north,arc,cone,tips,vertex,scale,add] <;> grind
theorem cap_data (b:Bool):0<crossing R b ∧ crossing R b<1 ∧ third R<(crossing R false)*(crossing R false) ∧
 β (bow R b) (crossing R b)=(crossing R false)*(crossing R false):=by
 have s:17*scale17 R=1:=Field.mul_inv_cancel (by grind)
 have half:=Field.mul_inv_cancel (show (2:R)≠0 by grind)
 have t:=scales (R:=R)
 have s2:(17*scale17 R)*(17*scale17 R)=1:=by rw [s];grind
 cases b <;> dsimp [crossing,β,bow] <;> grind
theorem rising (b:Bool)(t u:R)(t0:0≤t)(lt:t<u):β (bow R b) t<β (bow R b) u:=by
 have w:=windows (R:=R) b
 have d:=OrderedRing.mul_pos w.1 (show 0<t+u by grind)
 have x:=OrderedRing.mul_pos (show 0<u-t by grind) (show 0<1-bow R b+bow R b*(u+t) by grind)
 dsimp [β];grind
theorem yes (p:Tip)(b:Bool)(t:R)(lo:0≤t):
 slice (crossing R false) (chart p b t) ↔ t=crossing R b:=by
 have h:=cap_data (R:=R) b
 constructor
 · intro hit;have z:=hit.1;rw [zchart] at z
   by_cases a:t<crossing R b
   · have u:=rising b t _ lo a;grind
   · by_cases d:crossing R b<t
     · have u:=rising b _ t (by grind) d;grind
     · grind
 · rintro rfl;have w:=windows (R:=R) b
   exact ⟨(zchart _ _ _).trans h.2.2.2,fun k n=>interior _ _ _ _ _ w.1 w.2.1 h.1 h.2.1⟩
theorem transverse_cap (p:Tip)(b:Bool):
 Membrane.transverse (fun u=>(chart p b u).z-(crossing R false)*(crossing R false)) (crossing R b):=by
 let t:=crossing R b;let a:=bow R b;have w:=windows (R:=R) b;have h:=cap_data (R:=R) b
 have d:=OrderedRing.mul_pos w.1 h.1
 refine ⟨1-a+2*a*t,by dsimp [t,a];grind,?_⟩
 intro e ep;refine ⟨e,ep,?_⟩;intro y yl yh;refine ⟨a*(y-t),?_,?_,?_⟩
 · have q:=OrderedRing.mul_pos w.1 (show 0<y-t+e by dsimp [t];grind)
   have u:=OrderedRing.mul_nonneg (show 0≤1-a by dsimp [a];grind) (show 0≤e by grind);dsimp [a] at *;grind
 · have q:=OrderedRing.mul_pos w.1 (show 0<e-(y-t) by dsimp [t];grind)
   have u:=OrderedRing.mul_nonneg (show 0≤1-a by dsimp [a];grind) (show 0≤e by grind);dsimp [a] at *;grind
 · simp only [zchart];dsimp [a,t,β];grind
theorem necessary (complete:Membrane.orderComplete R)(height:V R→R)(q:Pattern)(f:Tip→Bool)
 (regular:∀p,Copy.use q p=true→Membrane.openSides (fun t=>height (chart p (f p) t)))
 (base:∀p,height (vertex (Membrane.foot p))<0)(top:0<height (vertex .north)):
 ∀p,Copy.use q p=true→∃t:R,0<t ∧ t<1 ∧ height (chart p (f p) t)=0:=by
 intro p on;apply Membrane.crosses complete _ (regular p on)
 · have h:chart p (f p) (0:R)=vertex (Membrane.foot p):=by cases p <;> apply (endpoints ..).1
   rw [h];exact base p
 · have h:chart p (f p) (1:R)=vertex .north:=by cases p <;> apply (endpoints ..).2
   rw [h];exact top
#print axioms yes
#print axioms transverse_cap
#print axioms necessary
end LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Rods
