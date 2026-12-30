import LQG.Kinematics.AnalyticMeshPhysicalArrays
/-! Final geometrical agreement certificate for Kolmogorov extension.
For every independently chosen pair of charts one constructs a common
finite cube and two explicit no-copy Haar circuits. Their path-value
arrays agree identically on EVERY point of the common cube. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.HaarCircuit
open Lean.Grind Polymer.Tetra
open LQG.Kinematics.PetalOrientation (Spin)
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def dim {ps:List (Input R)}(D:Chart ps):Nat:=(basis D).length
def array {ps:List (Input R)}(D:Chart ps)(A:(V R→Prop)→Spin R):Tuple (Spin R) (dim D):=pack (fun o=>A o.key) (basis D)
def bank {ps:List (Input R)}(D:Chart ps)(x:Tuple (Spin R) (dim D)):(V R→Prop)→Spin R:=
 fill Occurrence.key 1 (basis D) x
def observable {ps:List (Input R)}(D:Chart ps)(x:Tuple (Spin R) (dim D))(p:Input R)(hp:p∈ps):Spin R:=
 observe D (bank D x) p hp
theorem array_full {ps:List (Input R)}(D:Chart ps)(x:Tuple (Spin R) (dim D)):array D (bank D x)=x:=
 fill_realizes _ _ (basis_distinct D) _ x
theorem observed_array {ps:List (Input R)}(D:Chart ps)(A:(V R→Prop)→Spin R)(p:Input R)(hp:p∈ps):
 observable D (array D A) p hp=observe D A p hp:=
 observation_support D _ _ (fun k h=>fill_pack (default:=1) Occurrence.key (basis D) A k h) p hp
theorem projection_circuit (complete:orderComplete R){ps qs:List (Input R)}(D:Chart ps)(F:Chart qs)
 (sub:∀p∈ps,p∈qs)(inc:∀x∈D.m,x∈F.m):
 ∃code:Gate (dim F) (dim D),∀A:(V R→Prop)→Spin R,run code (array F A)=array D (projectFine inc (bare F.m A)):=by
 have legal:=blocks_legal D inc
 have find:∀k∈allKeys ((basis D).map (projectedWord inc)),k∈(basis F).map Occurrence.key:=by
   intro k h;obtain ⟨w,which,contains⟩:=List.mem_flatMap.mp h
   obtain ⟨o,_,rfl⟩:=List.mem_map.mp which;exact inside_finer_chart D F sub inc o k contains
 obtain ⟨code,eval⟩:=labelled_compile (R:=R) (basis F) Occurrence.key (basis D) (projectedWord inc) legal find
 refine ⟨code,?_⟩;intro A;exact (eval A).trans (pack_on (basis D) _ _ (fun o _=>projected_word_eval complete inc o A))
theorem concrete_agreement (complete:orderComplete R){ps qs:List (Input R)}(D:Chart ps)(E:Chart qs)
 (sub:∀p∈ps,p∈qs)(regular:compatible qs):
 ∃n:Nat,∃l:Gate n (dim D),∃r:Gate n (dim E),∀x:Tuple (Spin R) n,∀p (hp:p∈ps),
   observable D (run l x) p hp=observable E (run r x) p (sub _ hp):=by
 obtain ⟨W⟩:=common_chart complete D E sub regular
 obtain ⟨l,L⟩:=projection_circuit complete D W.F sub W.left
 obtain ⟨r,U⟩:=projection_circuit complete E W.F (fun _ h=>h) W.right
 refine ⟨dim W.F,l,r,?_⟩;intro x p hp
 let A:=bank W.F x
 have recover:array W.F A=x:=array_full _ x
 have left:=L A;have right:=U A;rw [recover] at left right
 rw [left,right,observed_array,observed_array]
 exact W.identical A p hp
#print axioms concrete_agreement
end LQG.Kinematics.AnalyticMesh.HaarCircuit
