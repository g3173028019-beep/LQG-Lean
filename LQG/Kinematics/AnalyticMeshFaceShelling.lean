import LQG.Kinematics.AnalyticMeshFaceWordPivot
/-! A triangular face-word substitution. Every final pivot holds the
holonomy of its own *initial literal face*, not the holonomy of an
already modified face. All untouched links and directions can be
prescribed independently at the end. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.FaceElimination
open Lean.Grind
open LQG.Kinematics.PetalOrientation (Spin)
variable {E F R:Type}[Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
attribute [local instance] Classical.propDecidable
def ShellOK:List (Cut E F)→Prop
 | []=>True
 | c::cs=>c.clean ∧ (∀t∈cs,lacks c.pivot t.boundary) ∧ ShellOK cs
def forward:List (Cut E F)→(E→Spin R)→(E→Spin R)
 | [],a=>a | s::ss,a=>forward ss (s.enter a)
def backward:List (Cut E F)→(E→Spin R)→(E→Spin R)
 | [],a=>a | s::ss,a=>s.leave (backward ss a)
theorem all_inverse (plan:List (Cut E F))(ok:ShellOK plan)(a:E→Spin R):
 backward plan (forward plan a)=a ∧ forward plan (backward plan a)=a:=by
 induction plan generalizing a with
 | nil=>exact ⟨rfl,rfl⟩
 | cons c cs ih=>
   obtain ⟨clean,_,next⟩:=ok;constructor
   · change c.leave (backward cs (forward cs (c.enter a)))=a;rw [(ih next (c.enter a)).1,(c.inverse clean a).1]
   · change forward cs (c.enter (c.leave (backward cs a)))=a;rw [(c.inverse clean _).2,(ih next a).2]
theorem spectator (plan:List (Cut E F))(a:E→Spin R)(e:E)(notUsed:∀c∈plan,e≠c.pivot):forward plan a e=a e:=by
 induction plan generalizing a with
 | nil=>rfl
 | cons c cs ih=>
   change forward cs (c.enter a) e=_
   rw [ih _ (fun u mem=>notUsed u (List.mem_cons_of_mem _ mem))]
   exact there _ _ (notUsed c List.mem_cons_self)
theorem Cut.has_pivot (c:Cut E F):c.pivot∈c.boundary.map Prod.fst:=by simp [Cut.boundary]
theorem original_face (plan:List (Cut E F))(ok:ShellOK plan)(a:E→Spin R)(c:Cut E F)(mem:c∈plan):
 forward plan a c.pivot=evalWord a c.boundary:=by
 induction plan generalizing a with
 | nil=>simp at mem
 | cons p ps ih=>
   obtain ⟨clean,safe,tail⟩:=ok
   rcases List.mem_cons.mp mem with eq|later
   · subst c
     have no:∀b∈ps,p.pivot≠b.pivot:=by
        intro b hb eq;exact safe b hb (eq ▸ b.has_pivot)
     change forward ps (p.enter a) p.pivot=_
     rw [spectator _ _ _ no,Cut.enter,here,Cut.literal]
   · change forward ps (p.enter a) c.pivot=_
     rw [ih tail _ later,Cut.enter,unaffected (safe c later)]
theorem prescribe (plan:List (Cut E F))(ok:ShellOK plan)(desired:E→Spin R):
 ∃a:E→Spin R,(∀c∈plan,evalWord a c.boundary=desired c.pivot) ∧
 (∀e:E,(∀c∈plan,e≠c.pivot)→a e=desired e):=by
 let a:=backward plan desired;have inv:forward plan a=desired:=(all_inverse plan ok desired).2
 refine ⟨a,fun c h=>(original_face _ ok a c h).symm.trans (congrFun inv c.pivot),?_⟩
 intro e h;exact (spectator plan a e h).symm.trans (congrFun inv e)
#print axioms original_face
#print axioms prescribe
end LQG.Kinematics.AnalyticMesh.FaceElimination
