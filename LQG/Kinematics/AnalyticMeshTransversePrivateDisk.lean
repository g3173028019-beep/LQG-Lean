import LQG.Kinematics.AnalyticMeshPrivateGraphBox
/-! An ordinary nonzero coordinate derivative at an interior link parameter
selects a plane with a positive transverse crossing; prove one-sided signs
from the limit of difference quotients, not an assumed oriented intersection.
The restriction of that plane to a private spatial box is an open disk. -/
namespace LQG.Kinematics.AnalyticMesh
open Lean.Grind Polymer.Tetra
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
inductive Axis3 | x | y | z deriving DecidableEq
def Axis3.read (i:Axis3)(u:V R):R:=match i with | .x=>u.x | .y=>u.y | .z=>u.z
def Axis3.normal (i:Axis3):V R:=match i with | .x=>⟨1,0,0⟩ | .y=>⟨0,1,0⟩ | .z=>⟨0,0,1⟩
def orientedLevel (i:Axis3)(up:Bool)(p q:V R):R:=if up then i.read q-i.read p else i.read p-i.read q
def differenceLimit (g:R→R)(t d:R):Prop:=∀e:R,0<e→∃r:R,0<r ∧ ∀s,near r t s→s≠t→
 ∃c:R,near e d c ∧ g s-g t=(s-t)*c
def regularPathAt (f:R→V R)(t:R):Prop:=∃i:Axis3,∃d:R,d≠0 ∧ differenceLimit (fun s=>i.read (f s)) t d
theorem level_normal (i:Axis3)(up:Bool)(p:V R):
 ∃v:V R,∀s:R,orientedLevel i up p (add p (scale s v))=s:=by
 cases up
 · exact ⟨scale (-1) i.normal,fun s=>by cases i <;> dsimp [orientedLevel,Axis3.read,Axis3.normal,add,scale] <;> grind⟩
 · exact ⟨i.normal,fun s=>by cases i <;> dsimp [orientedLevel,Axis3.read,Axis3.normal,add,scale] <;> grind⟩
theorem chooses_sides (g:R→R)(t d:R)(n:d≠0)(lim:differenceLimit g t d):
 ∃up:Bool,∃r:R,0<r ∧ ∀s,near r t s→let h:=if up then g s-g t else g t-g s
   (s<t→h<0) ∧ (t<s→0<h):=by
 by_cases pos:0<d
 · obtain ⟨r,rp,go⟩:=lim d pos;refine ⟨true,r,rp,?_⟩;intro s ns;dsimp
   constructor
   · intro lt;obtain ⟨c,⟨cl,_⟩,eq⟩:=go s ns (by grind)
     have mult:=OrderedRing.mul_pos (show 0<t-s by grind) (show 0<c by grind);grind
   · intro gt;obtain ⟨c,⟨cl,_⟩,eq⟩:=go s ns (by grind)
     have mult:=OrderedRing.mul_pos (show 0<s-t by grind) (show 0<c by grind);grind
 · obtain ⟨r,rp,go⟩:=lim (-d) (by grind);refine ⟨false,r,rp,?_⟩;intro s ns;dsimp
   constructor
   · intro lt;obtain ⟨c,⟨_,cu⟩,eq⟩:=go s ns (by grind)
     have mult:=OrderedRing.mul_pos (show 0<t-s by grind) (show 0< -c by grind);grind
   · intro gt;obtain ⟨c,⟨_,cu⟩,eq⟩:=go s ns (by grind)
     have mult:=OrderedRing.mul_pos (show 0<s-t by grind) (show 0< -c by grind);grind
structure PrivateDisk {ps:List (Input R)}(D:Chart ps)(a:Occurrence D)(t:R) where
 axis:Axis3
 up:Bool
 radius:R
 positive:0<radius
 leftRight:∀s,closedRange a.atom.lo a.atom.hi s→box radius (a.path.path t) (a.path.path s)→
   (s<t→orientedLevel axis up (a.path.path t) (a.path.path s)<0) ∧
   (t<s→0<orientedLevel axis up (a.path.path t) (a.path.path s))
 avoids:∀b∈basis D,b.key≠a.key→∀s,closedRange b.atom.lo b.atom.hi s→¬box radius (a.path.path t) (b.path.path s)
theorem transverse_private_disk (complete:orderComplete R){ps:List (Input R)}(D:Chart ps)(a:Occurrence D)
 (t:R)(interior:openRange a.atom.lo a.atom.hi t)(reg:regularPathAt a.path.path t):
 Nonempty (PrivateDisk D a t):=by
 obtain ⟨i,d,dn,test⟩:=reg
 obtain ⟨up,δ,dp,sides⟩:=chooses_sides _ t d dn test
 obtain ⟨r,rp,target,other⟩:=physical_private_box complete D a t interior δ dp
 exact ⟨⟨i,up,r,rp,fun s h hc=>sides s (target s h hc),other⟩⟩
#print axioms level_normal
#print axioms transverse_private_disk
end LQG.Kinematics.AnalyticMesh
