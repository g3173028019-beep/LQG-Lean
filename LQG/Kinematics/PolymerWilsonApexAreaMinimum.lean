import LQG.Kinematics.PolymerWilsonSeparatingMembrane
import LQG.Kinematics.PolymerWilsonPositiveArea
/-! Sharp geometric cost of the physical Wilson reference. For every
regular, finite-intersection separating cap around the selected apex,
the three compulsory, pairwise distinct Dirac-flux punctures already
supply 3√2 area units. The bound is attained by the open horizontal
disk: not an artifact of marking that disk in coordinates. -/
namespace LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane
open Lean.Grind Tetra
open LQG.Kinematics.PetalOrientation.WilsonReference.Flux (north)
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def transverse (f:R→R)(t:R):Prop:=
 ∃a:R,a≠0 ∧ ∀e:R,0<e→∃d:R,0<d ∧ ∀y:R,t-d<y→y<t+d→
  ∃u:R,-e<u ∧ u<e ∧ f y-f t=(y-t)*(a+u)
structure Catalogue (R:Type) [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] where
 height:V R→R
 openAlong :∀p,openSides (fun t=>height (path p t))
 bottom :∀p,height (vertex (foot p))<0
 top :0<height (vertex .north)
 hits :Tip→List R
 census :∀p t,t∈hits p ↔ 0<t ∧ t<1 ∧ height (path p t)=0
 regular :∀p t,t∈hits p→transverse (fun s=>height (path p s)) t
 simple :∀p,(hits p).Nodup
 other :R
 other_pos :0≤other
def sumStrand (w:R):List R→R | []=>0 | _::t=>w+sumStrand w t
theorem strand_nonnegative (w:R)(nn:0≤w)(xs:List R):0≤sumStrand w xs:=by
 induction xs with | nil=>change 0≤(0:R);grind | cons h t ih=>dsimp [sumStrand];grind
theorem compulsory (c:Catalogue R)(complete:orderComplete R)(p:Tip)(w:R)(nn:0≤w):
 w≤sumStrand w (c.hits p):=by
 obtain ⟨t,t0,t1,h⟩:=three complete c.height c.openAlong c.bottom c.top p
 have mem:=(c.census p t).mpr ⟨t0,t1,h⟩
 cases h:c.hits p with
 | nil=>simp [h] at mem
 | cons a as=>have q:=strand_nonnegative w nn as;dsimp [sumStrand];grind
def cost (c:Catalogue R)(w:R):R:=sumStrand w (c.hits .a)+sumStrand w (c.hits .b)+sumStrand w (c.hits .c)+c.other
theorem floor (c:Catalogue R)(complete:orderComplete R)(w:R)(nn:0≤w):3*w≤cost c w:=by
 have a:=compulsory c complete .a w nn;have b:=compulsory c complete .b w nn
 have d:=compulsory c complete .c w nn;have o:=c.other_pos;unfold cost;grind
theorem tip_height (p:Tip)(t:R):(path p t).z=t*t:=by
 cases p <;> dsimp [path,north,arc,cone,tips,vertex,α,β,add,scale] <;> grind
theorem base_height (p:Tip):(vertex (foot p):V R).z=0:=by cases p <;> rfl
theorem signs (s x:R)(sp:0<s)(xp:0≤x): (x*x-s*s<0 ↔ x<s) ∧ (0<x*x-s*s ↔ s<x):=by
 have h:0<x+s:=by grind
 have lo (q:x<s):x*x-s*s<0:=by have m:=OrderedRing.mul_pos (show 0<s-x by grind) h;grind
 have hi (q:s<x):0<x*x-s*s:=by have m:=OrderedRing.mul_pos (show 0<x-s by grind) h;grind
 constructor <;> constructor <;> intro x0
 · by_cases a:x<s;exact a
   by_cases b:s<x;have z:=hi b;grind
   grind
 · exact lo x0
 · by_cases a:s<x;exact a
   by_cases b:x<s;have z:=lo b;grind
   grind
 · exact hi x0
theorem parabolic (s:R)(sp:0<s):openSides (fun t=>t*t-s*s):=by
 intro x inside;have sx:=signs s x sp inside.1
 by_cases a:x<s
 · refine ⟨s-x,by grind,?_⟩;intro y iy _ hy
   have sy:=signs s y sp iy.1
   exact ⟨fun _=>sy.1.mpr (by grind),fun n=>by have e:=sx.2.mp n;grind⟩
 · by_cases b:s<x
   · refine ⟨x-s,by grind,?_⟩;intro y iy hy _
     have sy:=signs s y sp iy.1
     exact ⟨fun n=>by have e:=sx.1.mp n;grind,fun _=>sy.2.mpr (by grind)⟩
   · refine ⟨1,by grind,?_⟩;intro y iy _ _;have eq:x=s:=by grind
     subst x;constructor <;> intro h <;> grind
def plane (s:R)(sp:0<s)(su:s<1):Catalogue R where
 height v:=v.z-s*s
 openAlong p:=by simp only [tip_height];exact parabolic s sp
 bottom p:=by rw [base_height];have a:=OrderedRing.mul_pos sp sp;grind
 top:=by change 0<1-s*s;have a:=OrderedRing.mul_pos (show 0<1-s by grind) (show 0<1+s by grind);grind
 hits _:=[s]
 census p t:=by
  rw [List.mem_singleton];simp only [tip_height]
  constructor
  · rintro rfl;exact ⟨sp,su,by grind⟩
  · rintro ⟨t0,_,e⟩;exact height_root t s (by grind) sp (by grind)
 regular p t h:=by
  have eq:t=s:=List.mem_singleton.mp h;subst t
  refine ⟨2*s,by grind,?_⟩;intro e ep;refine ⟨e,ep,?_⟩;intro y lo hi
  refine ⟨y-s,by grind,by grind,?_⟩;simp only [tip_height];grind
 simple _:=by simp
 other:=0
 other_pos:=by grind
theorem attained (s w:R)(sp:0<s)(su:s<1):cost (plane s sp su) w=3*w:=by
 dsimp [cost,plane,sumStrand];grind
/-- The zero remainder used in the attaining catalogue is certified
against the actual graph, not just the three measured loop factors. -/
theorem open_disk_attains (s w:R)(sp:0<s)(su:s<1)(high:third R<s*s):
 cost (plane s sp su) w=3*w ∧ (∀t e,¬slice s (arc e 0 t)) ∧
 (∀t,0≤t→t≤1→(∀k n,¬slice s (leg k n t)) ∧ ¬slice s (segment (nodePos true) (nodePos false) t)) ∧
 (∀e t,0≤t→(slice s (arc e 1 t) ↔ e∈northBonds ∧ t=s)) :=
 ⟨attained s w sp su,fun t e=>no_straight s t e,no_old_graph s high,fun e t lo=>punctures e s t lo sp su⟩
#print axioms floor
#print axioms open_disk_attains
end LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane
