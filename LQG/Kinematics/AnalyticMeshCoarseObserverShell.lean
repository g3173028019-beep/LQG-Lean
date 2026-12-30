import LQG.Kinematics.AnalyticMeshCoarseObserverPivots
import LQG.Kinematics.AnalyticMeshFaceTreeCoordinates
/-! A shelling with prescribed exclusions, not the free-boundary shell:
all old observer words survive unchanged while every selected unanchored
fine face is read in an independent pivot of the original Haar bank. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.FaceElimination.CommonGrid.Observer
open CommonGrid Lean.Grind
attribute [local instance] Classical.propDecidable
variable {n m:Nat}
private theorem minmem {T:Type}(r:T→Nat)(a:T)(xs:List T):
 ∃p∈a::xs,∀x∈a::xs,r p≤r x:=by
 induction xs generalizing a with
 | nil=>exact ⟨a,List.mem_cons_self,fun x h=>(List.mem_singleton.mp h) ▸ Nat.le_refl _⟩
 | cons b ys ih=>
   obtain ⟨p,mem,small⟩:=ih b
   by_cases before:r a≤r p
   · refine ⟨a,List.mem_cons_self,?_⟩;intro x hx;rcases List.mem_cons.mp hx with e|he
     · subst x;exact Nat.le_refl _
     · exact Nat.le_trans before (small _ he)
   · refine ⟨p,List.mem_cons_of_mem _ mem,?_⟩;intro x hx;rcases List.mem_cons.mp hx with e|he
     · subst x;omega
     · exact small _ he
structure Relative (hm:0<m)(xs:List (Grid.Faces n))(p:List (Cut Edge (Grid.Faces n))):Prop where
 shell:ShellOK p
 slot:∀c∈p,c.pivot=pivot m c.face
 actual:∀c∈p,c.boundary=word (cell m hm c.face)
 chosen:(p.map Cut.face).Perm xs
 goodSlot:∀c∈p,good m c.face
theorem relative (hm:0<m)(xs:List (Grid.Faces n))(no:xs.Nodup)(admit:∀x∈xs,good m x):
 ∃p,Relative hm xs p:=by
 cases xs with
 | nil=>exact ⟨[],⟨trivial,by simp,by simp,List.Perm.nil,by simp⟩⟩
 | cons a ws=>
   let all:=a::ws;obtain ⟨f,inList,first⟩:=minmem rank a ws
   obtain ⟨c,name,whereAt,which,clean⟩:=split_face (word (cell m hm f)) f (pivot m f) (uniqueness _) (used hm f)
   have nd:all.Nodup:=no
   obtain ⟨p,rest⟩:=relative hm (all.erase f) (nd.erase _) (fun j h=>admit j (nd.mem_erase_iff.mp h).2)
   refine ⟨c::p,⟨⟨clean,?_,rest.shell⟩,?_,?_,?_,?_⟩⟩
   · intro q iq hit
     have hmem:=rest.chosen.mem_iff.mp (List.mem_map.mpr ⟨q,iq,rfl⟩ : q.face∈p.map Cut.face)
     obtain ⟨diff,h⟩:=nd.mem_erase_iff.mp hmem
     rw [whereAt,rest.actual q iq] at hit
     rcases triangle hm f q.face hit with eq|lt
     · exact diff eq.symm
     · exact (Nat.not_lt_of_ge (first _ h)) lt
   · intro q h;rcases List.mem_cons.mp h with eq|iq
     · subst q;rw [name,whereAt]
     · exact rest.slot _ iq
   · intro q h;rcases List.mem_cons.mp h with eq|iq
     · subst q;rw [name,which]
     · exact rest.actual _ iq
   · change (c.face::p.map Cut.face).Perm all
     rw [name];exact (rest.chosen.cons f).trans (List.perm_cons_erase inList).symm
   · intro q h;rcases List.mem_cons.mp h with eq|iq
     · subst q;rw [name];exact admit _ inList
     · exact rest.goodSlot _ iq
termination_by xs.length
decreasing_by
 rw [List.length_erase_of_mem inList]
 have eq:xs=a::ws:=by assumption
 rw [eq];simp [all]
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
open LQG.Kinematics.PetalOrientation (Spin)
theorem Relative.frozen {hm:0<m}{xs:List (Grid.Faces n)}{p:List (Cut Edge (Grid.Faces n))}
 (v:Relative hm xs p)(e:Grid.Edges m)(a:Edge→Spin R):
 evalWord (forward p a) (pieces n e)=evalWord a (pieces n e):=by
 apply word_congr;intro s hs;apply spectator;intro c hc eq
 rw [eq,v.slot c hc] at hs;exact free_old _ (v.goodSlot _ hc) e hs
theorem Relative.read {hm:0<m}{xs:List (Grid.Faces n)}{p:List (Cut Edge (Grid.Faces n))}
 (v:Relative hm xs p)(f:Grid.Faces n)(hf:f∈xs)(a:Edge→Spin R):
 forward p a (pivot m f)=evalWord a (word (cell m hm f)):=by
 obtain ⟨c,mem,id⟩:=List.mem_map.mp (v.chosen.mem_iff.mpr hf)
 rw [←id,←v.slot _ mem,←v.actual _ mem]
 exact original_face _ v.shell a c mem
theorem Relative.pivot_injective {hm:0<m}{xs:List (Grid.Faces n)}{p:List (Cut Edge (Grid.Faces n))}
 (v:Relative hm xs p){f g:Grid.Faces n}(hf:f∈xs)(hg:g∈xs)(e:pivot m f=pivot m g):f=g:=by
 have h:=used hm g;rw [←e] at h;rcases triangle hm f g h with eq|less;exact eq
 have k:=used hm f;rw [e] at k;rcases triangle hm g f k with eq|smaller;exact eq.symm
 omega
#print axioms relative
#print axioms Relative.frozen
#print axioms Relative.read
end LQG.Kinematics.AnalyticMesh.FaceElimination.CommonGrid.Observer
