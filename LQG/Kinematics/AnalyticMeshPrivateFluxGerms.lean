import LQG.Kinematics.AnalyticMeshTransversePrivateDisk
/-! Actual one-sided germ readout at the engineered transverse puncture;
also suppress every endpoint outside that puncture, including other
intersections with the infinite extension of the coordinate plane. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh
open Lean.Grind Polymer.Tetra ClosedCarrier ClosedCarrier.Laws
open LQG.Kinematics.PetalOrientation (Spin)
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (smaller)
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
variable {ps:List (Input R)}{D:Chart ps}{a:Occurrence D}{t:R}
def PrivateDisk.H (d:PrivateDisk D a t):V R→R:=orientedLevel d.axis d.up (a.path.path t)
def PrivateDisk.supports (d:PrivateDisk D a t)(K:V R→Spin R):Prop:=∀p,¬box d.radius (a.path.path t) p→K p=1
theorem PrivateDisk.hits (d:PrivateDisk D a t):d.H (a.path.path t)=0:=by
 dsimp [PrivateDisk.H,orientedLevel];split <;> grind
theorem down_or_up (f:R→V R)(t:R)(c:pathContinuous f)(e:R)(ep:0<e):ev t (fun s=>box e (f t) (f s)):=by
 have X:ev t (fun s=>near e (f t).x (f s).x):=c.1 t e ep
 have Y:ev t (fun s=>near e (f t).y (f s).y):=c.2.1 t e ep
 have Z:ev t (fun s=>near e (f t).z (f s).z):=c.2.2 t e ep
 exact ev.both X (ev.both Y Z)
theorem side_at_witness {m:List (V R)}{f:R→V R}(b:Atom f m)(H:V R→R)(ok:surfaceAdapted f H b)
 {s:R}(ins:openRange b.lo b.hi s):(H (f s)<0→side b H=.below) ∧ (0<H (f s)→side b H=.above):=by
 rcases ok with zero|pos|neg
 · have e:=zero s (closed_of_open ins);exact ⟨fun h=>by grind,fun h=>by grind⟩
 · simp only [side,if_pos pos];have h:=pos s ins;exact ⟨fun n=>by grind,fun _=>by trivial⟩
 · rw [side_of_below b H neg];have h:=neg s ins;exact ⟨fun _=>rfl,fun g=>by grind⟩
theorem PrivateDisk.ends_sides (d:PrivateDisk D a t){M:List (V R)}(b:Atom a.path.path M)
 (inA:Subarc b a.atom.lo a.atom.hi)(ok:surfaceAdapted a.path.path d.H b):
 (b.hi=t→side b d.H=.below) ∧ (b.lo=t→side b d.H=.above):=by
 obtain ⟨r,rp,close⟩:=down_or_up a.path.path t a.path.continuous d.radius d.positive
 have length:=b.direction;obtain ⟨v,vp,vr,vl⟩:=smaller r (b.hi-b.lo) rp (by grind)
 constructor
 · intro eq;let s:=t-v
   have inside:openRange b.lo b.hi s:=by dsimp [s,openRange];constructor <;> grind
   have hcan:=restrict_range inA.lower inA.upper s (closed_of_open inside)
   have c:=close s (by dsimp [s,near];constructor <;> grind)
   exact (side_at_witness b d.H ok inside).1 ((d.leftRight s hcan c).1 (by dsimp [s];grind))
 · intro eq;let s:=t+v
   have inside:openRange b.lo b.hi s:=by dsimp [s,openRange];constructor <;> grind
   have hcan:=restrict_range inA.lower inA.upper s (closed_of_open inside)
   have c:=close s (by dsimp [s,near];constructor <;> grind)
   exact (side_at_witness b d.H ok inside).2 ((d.leftRight s hcan c).2 (by dsimp [s];grind))
theorem vertex_one (H:V R→R)(K:V R→Spin R)(S:Side)(p:V R)(e:K p=1):atVertex H K S p=1:=by
 unfold atVertex;split
 · cases S <;> simp only [atGerm,e,inv_unit]
 · rfl
theorem PrivateDisk.quiet (d:PrivateDisk D a t)(K:V R→Spin R)(sup:d.supports K)(S:Side)
 (s:R)(inA:closedRange a.atom.lo a.atom.hi s)(ne:s≠t):atVertex d.H K S (a.path.path s)=1:=by
 by_cases h:box d.radius (a.path.path t) (a.path.path s)
 · have notZero:d.H (a.path.path s)≠0:=by
     by_cases u:s<t
     · have e:=(d.leftRight _ inA h).1 u;change d.H (a.path.path s)<0 at e;grind
     · have e:=(d.leftRight _ inA h).2 (by grind);change 0<d.H (a.path.path s) at e;grind
   simp only [atVertex,if_neg notZero]
 · exact vertex_one _ _ _ _ (sup _ h)
theorem PrivateDisk.silent (d:PrivateDisk D a t)(K:V R→Spin R)(sup:d.supports K)(S:Side)
 (b:Occurrence D)(mem:b∈basis D)(ne:b.key≠a.key)(s:R)(h:closedRange b.atom.lo b.atom.hi s):atVertex d.H K S (b.path.path s)=1:=
 vertex_one _ _ _ _ (sup _ (d.avoids b mem ne s h))
#print axioms PrivateDisk.ends_sides
#print axioms PrivateDisk.quiet
end LQG.Kinematics.AnalyticMesh
