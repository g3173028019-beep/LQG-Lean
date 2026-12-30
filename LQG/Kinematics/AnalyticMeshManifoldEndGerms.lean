import LQG.Kinematics.AnalyticMeshManifoldPrivateDisk
/-! Read each end germ inside the actual transverse surface chart; do not
infer the side from a whole edge that may leave and re-enter that chart.
The chart's arbitrary continuation never contributes outside the region. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom
open Lean.Grind ClosedCarrier ClosedCarrier.Laws
open LQG.Kinematics.PetalOrientation (Spin)
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (smaller)
variable {R P:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
attribute [local instance] Classical.propDecidable
variable {S:Space P}{es:List (Edge S R)}{D:Graph es}{a:Cell D}{t:R}
def endTime {f:R→P}{m:List P}(b:Atom f m)(start:Bool):R:=if start then b.lo else b.hi
def endTest {f:R→P}{m:List P}(b:Atom f m)(start:Bool)(test:R→Prop):Prop:=
 ∃r:R,0<r ∧ ∀v,near r (endTime b start) v→openRange b.lo b.hi v→test v
def germSide {f:R→P}{m:List P}(b:Atom f m)(start:Bool)(H:P→R):Side:=
 if endTest b start (fun v=>0<H (f v)) then .above else if endTest b start (fun v=>H (f v)<0) then .below else .on
theorem incompatible_ends {f:R→P}{m:List P}(b:Atom f m)(st:Bool)(H:P→R)(p:endTest b st (fun v=>0<H (f v)))
 (n:endTest b st (fun v=>H (f v)<0)):False:=by
 obtain ⟨r,rp,pos⟩:=p;obtain ⟨k,kp,neg⟩:=n
 obtain ⟨d,dp,dr,dk⟩:=smaller r k rp kp
 have length:=b.direction;obtain ⟨u,up,ud,ul⟩:=smaller d (b.hi-b.lo) dp (by grind)
 cases st
 · have w:openRange b.lo b.hi (b.hi-u):=by constructor <;> grind
   have x:=pos _ (by change near r b.hi (b.hi-u);dsimp [near];constructor <;> grind) w
   have y:=neg _ (by change near k b.hi (b.hi-u);dsimp [near];constructor <;> grind) w;grind
 · have w:openRange b.lo b.hi (b.lo+u):=by constructor <;> grind
   have x:=pos _ (by change near r b.lo (b.lo+u);dsimp [near];constructor <;> grind) w
   have y:=neg _ (by change near k b.lo (b.lo+u);dsimp [near];constructor <;> grind) w;grind
theorem Disk.germ_incident (d:Disk a t){m:List P}(b:Atom a.edge.path m)(fit:Subarc b a.atom.lo a.atom.hi):
 (b.hi=t→germSide b false d.level=.below) ∧ (b.lo=t→germSide b true d.level=.above):=by
 obtain ⟨δ,dp,patch⟩:=a.edge.continuous t d.region d.around
 constructor
 · intro nearT;have n:endTest b false (fun v=>d.level (a.edge.path v)<0):=by
     refine ⟨δ,dp,?_⟩;intro v vicinity inn
     change near δ b.hi v at vicinity
     have c:=patch v (nearT ▸ vicinity)
     exact (d.oneSided v (restrict_range fit.lower fit.upper v (closed_of_open inn)) c).1 (nearT ▸ inn.2)
   simp only [germSide,if_neg (fun h=>incompatible_ends b false d.level h n),if_pos n]
 · intro nearT;have p:endTest b true (fun v=>0<d.level (a.edge.path v)):=by
     refine ⟨δ,dp,?_⟩;intro v vicinity inn
     change near δ b.lo v at vicinity
     have c:=patch v (nearT ▸ vicinity)
     exact (d.oneSided v (restrict_range fit.lower fit.upper v (closed_of_open inn)) c).2 (nearT ▸ inn.1)
   simp only [germSide,if_pos p]
def Disk.factor (d:Disk a t)(K:P→Spin R){f:R→P}{m:List P}(b:Atom f m)(st:Bool):Spin R:=
 let x:=f (endTime b st)
 if d.region x ∧ d.level x=0 then atGerm (germSide b st d.level) (K x) else 1
theorem Disk.regular_origin (d:Disk a t):d.level (a.edge.path t)=0:=by dsimp [Disk.level,orientedLevel];split <;> grind
theorem Disk.same_edge_quiet (d:Disk a t)(K:P→Spin R){m:List P}(b:Atom a.edge.path m)(fit:Subarc b a.atom.lo a.atom.hi)
 (st:Bool)(ne:endTime b st≠t):d.factor K b st=1:=by
 have bound:closedRange a.atom.lo a.atom.hi (endTime b st):=by cases st;exact fit.finishes.2;exact fit.finishes.1
 have off:¬(d.region (a.edge.path (endTime b st)) ∧ d.level (a.edge.path (endTime b st))=0):=fun h=>ne ((d.punctures _ bound h.1).1 h.2)
 simp only [factor,if_neg off]
theorem Disk.other_factor (d:Disk a t)(K:P→Spin R)(b:Cell D)(mem:b∈basisOf D)(ne:b.key≠a.key)
 {m:List P}(e:Atom b.edge.path m)(fit:Subarc e b.atom.lo b.atom.hi)(st:Bool):d.factor K e st=1:=by
 have h:closedRange b.atom.lo b.atom.hi (endTime e st):=by cases st;exact fit.finishes.2;exact fit.finishes.1
 have no:=d.others b mem ne _ h;unfold factor;rw [if_neg (fun live=>no live.1)]
#print axioms Disk.germ_incident
#print axioms Disk.other_factor
end LQG.Kinematics.AnalyticMesh.AtlasGeom
