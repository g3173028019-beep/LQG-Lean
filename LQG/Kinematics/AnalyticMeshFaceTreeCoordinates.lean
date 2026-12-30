import LQG.Kinematics.AnalyticMeshFaceDualExposure
/-! Construct the physical elimination order from connected dual
incidence; an ordering or pre-selected tree is NOT an extra hypothesis.
Each face is used exactly once in each requested finite set. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.FaceElimination
open Lean.Grind
open LQG.Kinematics.PetalOrientation (Spin)
variable {E F:Type}
attribute [local instance] Classical.propDecidable
structure Valid (G:Sheet E F)(xs:List F)(plan:List (Cut E F)):Prop where
 shell:ShellOK plan
 exactFaces:∀c∈plan,c.boundary=G.word c.face
 perm:(plan.map Cut.face).Perm xs
theorem Sheet.plan (G:Sheet E F)(xs:List F)(nd:xs.Nodup):∃plan:List (Cut E F),Valid G xs plan:=by
 cases xs with
 | nil=>exact ⟨[],⟨trivial,by simp,List.Perm.nil⟩⟩
 | cons k ks=>
   let whole:=k::ks;have non:∃f,f∈whole:=⟨k,List.mem_cons_self⟩
   obtain ⟨f,e,hf,he,unique⟩:=G.expose (fun i=>i∈whole) non
   obtain ⟨p,face,pivot,boundary,clean⟩:=split_face _ f e (G.simple f) he
   obtain ⟨cs,v⟩:=G.plan (whole.erase f) (nd.erase _)
   refine ⟨p::cs,⟨⟨clean,?_,v.shell⟩,?_,?_⟩⟩
   · intro t ht hit
     have sub:=v.perm.mem_iff.mp (List.mem_map.mpr ⟨t,ht,rfl⟩ : t.face∈cs.map Cut.face)
     have hnd:whole.Nodup:=nd;have both:=hnd.mem_erase_iff.mp sub
     rw [v.exactFaces t ht,pivot] at hit
     exact both.1 (unique t.face both.2 hit)
   · intro t ht;rcases List.mem_cons.mp ht with eq|mem
     · subst t;rw [face,boundary]
     · exact v.exactFaces _ mem
   · change (p.face::cs.map Cut.face).Perm whole
     rw [face];exact (v.perm.cons f).trans (List.perm_cons_erase hf).symm
termination_by xs.length
decreasing_by
 rw [List.length_erase_of_mem hf]
 have eq:xs=k::ks:=by assumption
 rw [eq]
 simp [whole]
variable {R:Type}[Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def want (target:F→Spin R)(external:E→Spin R):List (Cut E F)→(E→Spin R)
 | []=>external | c::cs=>put (want target external cs) c.pivot (target c.face)
theorem desired_read (p:List (Cut E F))(ok:ShellOK p)(c:Cut E F)(member:c∈p)(target:F→Spin R)(external:E→Spin R):
 want target external p c.pivot=target c.face:=by
 induction p with
 | nil=>simp at member
 | cons q qs ih=>
   rcases List.mem_cons.mp member with id|later
   · subst c;exact here .. 
   · have ne:c.pivot≠q.pivot:=fun eq=>ok.2.1 c later (eq ▸ c.has_pivot)
     rw [want,there _ _ ne];exact ih ok.2.2 later
theorem outside_read (p:List (Cut E F))(e:E)(ne:∀c∈p,e≠c.pivot)(target:F→Spin R)(external:E→Spin R):
 want target external p e=external e:=by
 induction p with
 | nil=>rfl
 | cons c cs ih=>rw [want,there _ _ (ne c List.mem_cons_self)];exact ih (fun k h=>ne k (List.mem_cons_of_mem _ h))
theorem Valid.realizes {G:Sheet E F}{xs:List F}{p:List (Cut E F)}(v:Valid G xs p)
 (target:F→Spin R)(external:E→Spin R):∃a:E→Spin R,(∀f∈xs,evalWord a (G.word f)=target f) ∧
 (∀e:E,(∀c∈p,e≠c.pivot)→a e=external e):=by
 obtain ⟨a,piv,other⟩:=prescribe _ v.shell (want target external p)
 refine ⟨a,?_,?_⟩
 · intro f hf;obtain ⟨c,hc,eq⟩:=List.mem_map.mp (v.perm.mem_iff.mpr hf)
   rw [←eq,←v.exactFaces c hc,piv c hc,desired_read _ v.shell c hc]
 · intro e h;exact (other e h).trans (outside_read p e h target external)
#print axioms Sheet.plan
#print axioms Valid.realizes
end LQG.Kinematics.AnalyticMesh.FaceElimination
