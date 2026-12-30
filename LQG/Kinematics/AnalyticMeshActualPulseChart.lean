import LQG.Kinematics.AnalyticMeshPunctureHalfRotation
/-! Construct a real common flux-adapted finer graph (including both cut
subtrees) and realize the selected private rotation on its projection
back to the old graph. No sampled fine state or preassigned adapted grid. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh
open Lean.Grind Polymer.Tetra ClosedCarrier ClosedCarrier.Laws
open LQG.Kinematics.PetalOrientation (Spin)
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
variable {ps:List (Input R)}{D:Chart ps}{a:Occurrence D}{t:R}
theorem interval_cut {P:Type}(f:R→P)(inj:embedding f)(M:List P){l u:R}(beg:0≤l)(fin:u≤1)(lt:l<u)
 (start:f l∈M)(stop:f u∈M):Nonempty (Tree f M l u):=by
 obtain ⟨ts,spec⟩:=finite_preimage f inj M
 exact cut_tree f M ts (fun t h=>((spec t).1 h).2) beg fin lt start stop (fun s h hit=>(spec s).2
   ⟨by obtain ⟨ll,uu⟩:=h;constructor <;> grind,hit⟩)
structure PulseChart (d:PrivateDisk D a t) where
 fine:Chart ps
 includeMarks:∀p∈D.m,p∈fine.m
 left:Tree a.path.path fine.m a.atom.lo t
 right:Tree a.path.path fine.m t a.atom.hi
 adapted:∀i∈ps,∀e:Atom i.path fine.m,surfaceAdapted i.path d.H e
theorem producePulseChart (complete:orderComplete R)(d:PrivateDisk D a t)(regular:compatible ps)(inside:openRange a.atom.lo a.atom.hi t)
 (test:∀i∈ps,levelTest (fun s=>d.H (i.path s)))(cts:∀i∈ps,∀s,continuouslyAt (fun u=>d.H (i.path u)) s):
 Nonempty (PulseChart d):=by
 obtain ⟨M,want,tr,geo,adapt⟩:=graph_and_surfaces complete Input.path (fun _:Unit=>d.H) ps [()] (a.path.path t::D.m)
   (fun p _=>p.continuous) (fun p _=>p.embedded) regular (fun i hi _ _=>test i hi) (fun i hi _ _=>cts i hi)
 have inc:∀p∈D.m,p∈M:=fun p h=>want p (List.mem_cons_of_mem _ h)
 have hit:a.path.path t∈M:=want _ (List.mem_cons_self ..)
 have phy:=on_segment a.atom (closed_of_open inside)
 exact ⟨⟨⟨M,fun i h=>Classical.choice (tr i h),geo⟩,inc,
   Classical.choice (interval_cut a.path.path a.path.embedded M a.atom.begin0 phy.2 inside.1 (inc _ a.atom.left) hit),
   Classical.choice (interval_cut a.path.path a.path.embedded M phy.1 a.atom.end1 inside.2 hit (inc _ a.atom.right)),
   fun i h=>adapt i h () (by simp)⟩⟩
def PulseChart.L {d:PrivateDisk D a t}(P:PulseChart d)(W:GeometricRead P.fine.m):Spin R:=readTree (W.value a.path.path) P.left
def PulseChart.U {d:PrivateDisk D a t}(P:PulseChart d)(W:GeometricRead P.fine.m):Spin R:=readTree (W.value a.path.path) P.right
theorem PulseChart.exact (complete:orderComplete R){d:PrivateDisk D a t}(P:PulseChart d)(K:V R→Spin R)
 (sup:d.supports K)(inside:openRange a.atom.lo a.atom.hi t)(W:GeometricRead P.fine.m):
 directedValue (projectFine P.includeMarks W) a.atom=P.L W*P.U W ∧
 directedValue (projectFine P.includeMarks (W.acted d.H K)) a.atom=P.L W*(K (a.path.path t)*K (a.path.path t))*P.U W ∧
 ∀b∈basis D,b.key≠a.key→directedValue (projectFine P.includeMarks (W.acted d.H K)) b.atom=directedValue (projectFine P.includeMarks W) b.atom:=by
 have C:=P.includeMarks
 constructor
 · exact coarse_value complete C W a.carrier (.join P.left P.right)
 constructor
 · exact (coarse_value complete C (W.acted d.H K) a.carrier (.join P.left P.right)).trans (d.actual_insert K sup _ inside P.left P.right (P.adapted a.path a.included))
 · intro b mem ne;let T:=canonTree C b.carrier
   exact (coarse_value complete C (W.acted d.H K) b.carrier T).trans ((d.quiet_spectator K sup b mem ne _ T).trans (coarse_value complete C W b.carrier T).symm)
#print axioms producePulseChart
#print axioms PulseChart.exact
end LQG.Kinematics.AnalyticMesh
