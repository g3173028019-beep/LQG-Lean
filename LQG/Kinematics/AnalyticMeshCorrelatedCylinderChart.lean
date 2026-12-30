import LQG.Kinematics.AnalyticMeshFullBlockIndependence
/-! Correlated holonomy queries from two completely independently chosen
analytic charts are equal after pulling both to a geometric common
refinement, even with overlapping paths, opposite traversals and
tangencies. The maps to the two finite coordinate bases are precisely
the disjoint nonempty signed blocks that preserve product Haar. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh
open Lean.Grind Polymer.Tetra
open LQG.Kinematics.PetalOrientation (Spin)
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def observe {ps:List (Input R)}(D:Chart ps)(A:(V R→Prop)→Spin R)(p:Input R)(member:p∈ps):Spin R:=
 readTree (fun a=>directedValue A a) (D.tree p member)
theorem observation_support {ps:List (Input R)}(D:Chart ps)(A B:(V R→Prop)→Spin R)
 (agree:∀k∈(basis D).map Occurrence.key,A k=B k)(p:Input R)(hp:p∈ps):observe D A p hp=observe D B p hp:=by
 apply read_congr;intro a _
 change chooseDirection _ _ (A (imageKey a))=chooseDirection _ _ (B (imageKey a))
 rw [agree _ (basis_complete D p hp a)]
theorem observed_refinement (complete:orderComplete R){ps qs:List (Input R)}(D:Chart ps)(F:Chart qs)
 (subset:∀p∈ps,p∈qs)(inc:∀x∈D.m,x∈F.m)(A:(V R→Prop)→Spin R)(p:Input R)(hp:p∈ps):
 observe D (projectFine inc (bare F.m A)) p hp=observe F A p (subset _ hp):=by
 let grow:=fun a:Atom p.path D.m=>canonTree inc ⟨p.path,a,p.embedded,p.continuous⟩
 let T:=D.tree p hp
 have select:observe D (projectFine inc (bare F.m A)) p hp=readTree (fun a=>readTree ((bare F.m A).value p.path) (grow a)) T:=by
   apply read_congr;intro a _;exact coarse_value complete inc _ ⟨p.path,a,p.embedded,p.continuous⟩ (grow a)
 rw [select,←read_graft];exact unique_transport _ (graft grow T) (F.tree p (subset p hp))
structure CommonChart {ps qs:List (Input R)}(D:Chart ps)(E:Chart qs)(subset:∀p∈ps,p∈qs) where
 F:Chart qs
 left:∀x∈D.m,x∈F.m
 right:∀x∈E.m,x∈F.m
 identical:∀A p (hp:p∈ps),observe D (projectFine left (bare F.m A)) p hp=observe E (projectFine right (bare F.m A)) p (subset _ hp)
theorem common_chart (complete:orderComplete R){ps qs:List (Input R)}(D:Chart ps)(E:Chart qs)
 (subset:∀p∈ps,p∈qs)(regular:compatible qs):Nonempty (CommonChart D E subset):=by
 obtain ⟨F,all⟩:=presentation complete qs regular (D.m++E.m)
 let l:=fun x (h:x∈D.m)=>all x (List.mem_append.mpr (.inl h))
 let r:=fun x (h:x∈E.m)=>all x (List.mem_append.mpr (.inr h))
 refine ⟨⟨F,l,r,?_⟩⟩
 intro A p hp;exact (observed_refinement complete D F subset l A p hp).trans (observed_refinement complete E F (fun _ h=>h) r A p (subset p hp)).symm
theorem both_haar_certificates {ps qs:List (Input R)}{D:Chart ps}{E:Chart qs}{sub:∀p∈ps,p∈qs}(K:CommonChart D E sub):
 legalWords ((basis D).map (projectedWord K.left)) ∧ legalWords ((basis E).map (projectedWord K.right)) ∧
 (∀o:Occurrence D,∀k∈(projectedWord K.left o).map Prod.fst,k∈(basis K.F).map Occurrence.key) ∧
 (∀o:Occurrence E,∀k∈(projectedWord K.right o).map Prod.fst,k∈(basis K.F).map Occurrence.key):=
 ⟨blocks_legal D K.left,blocks_legal E K.right,fun o k h=>inside_finer_chart D K.F sub K.left o k h,
   fun o k h=>inside_finer_chart E K.F (fun _ h=>h) K.right o k h⟩
#print axioms observation_support
#print axioms common_chart
#print axioms both_haar_certificates
end LQG.Kinematics.AnalyticMesh
