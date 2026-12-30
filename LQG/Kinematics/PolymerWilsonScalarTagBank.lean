import LQG.Kinematics.PolymerWilsonRelationalIncidence
/-! One normalizable polymer scalar state with six DISTINCT nonzero
integer charges, built by six point holonomies from the vacuum.
Any simultaneous spatial motion that preserves this matter ket
actually carries each of its six marked points to itself. -/
namespace LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Rods
open Lean.Grind Tetra
def bankTags:List Tag:=[(.a,false),(.a,true),(.b,false),(.b,true),(.c,false),(.c,true)]
def number:Tag→Int
 | (.a,false)=>1 | (.a,true)=>2 | (.b,false)=>3 | (.b,true)=>4 | (.c,false)=>5 | (.c,true)=>6
theorem number_ne (i:Tag):number i≠0:=by obtain ⟨p,b⟩:=i;cases p <;> cases b <;> decide
theorem fingerprint (i j:Tag)(h:number i=number j):i=j:=by
 obtain ⟨p,b⟩:=i;obtain ⟨q,c⟩:=j
 cases p <;> cases q <;> cases b <;> cases c <;> first | rfl | contradiction
theorem all_tags (i:Tag):i∈bankTags:=by obtain ⟨p,b⟩:=i;cases p <;> cases b <;> decide
theorem no_repeat:bankTags.Nodup:=by decide
variable {X:Type} [DecidableEq X]
def deposit (pt:Tag→X):List Tag→Charge X Int
 | []=>empty | k::t=>pointShift (pt k) (number k) (deposit pt t)
def bank (pt:Tag→X):Charge X Int:=deposit pt bankTags
theorem at_label (pt:Tag→X)(inj:∀i j,pt i=pt j→i=j)(l:List Tag)(nd:l.Nodup)(i:Tag):
 (deposit pt l).atSite (pt i)=if i∈l then number i else 0:=by
 induction l with
 | nil=>simp [deposit,empty]
 | cons j l ih=>
  obtain ⟨fresh,tail⟩:=List.nodup_cons.mp nd
  by_cases e:i=j
  · subst j;simp [deposit,pointShift,ih tail,fresh]
  · have bad:pt i≠pt j:=fun u=>e (inj _ _ u)
    simp [deposit,pointShift,ih tail,e,bad]
theorem common (pt:Tag→X)(inj:∀i j,pt i=pt j→i=j)(i:Tag):(bank pt).atSite (pt i)=number i:=by
 rw [bank,at_label pt inj _ no_repeat,if_pos (all_tags _)]
theorem empty_off (pt:Tag→X)(x:X)(away:∀i,pt i≠x)(l:List Tag):(deposit pt l).atSite x=0:=by
 induction l with
 | nil=>rfl
 | cons h l ih=>have ne:x≠pt h:=Ne.symm (away h);simp [deposit,pointShift,ne,ih]
theorem only (pt:Tag→X)(inj:∀i j,pt i=pt j→i=j)(k:Tag)(x:X):
 (bank pt).atSite x=number k ↔ x=pt k:=by
 constructor
 · intro e;by_cases existsPt:∃j,pt j=x
   · obtain ⟨j,rfl⟩:=existsPt;rw [common pt inj] at e;rw [fingerprint j k e]
   · have no:∀i,pt i≠x:=fun i h=>existsPt ⟨i,h⟩
     have zero:=empty_off pt x no bankTags;change (bank pt).atSite x=0 at zero
     exact False.elim (number_ne k (e.symm.trans zero))
 · rintro rfl;apply common pt inj
theorem fixes (F:Motion X)(pt:Tag→X)(inj:∀i j,pt i=pt j→i=j)(same:carry F (bank pt)=bank pt):
 ∀k,F.go (pt k)=pt k:=by
 intro k;have h:=congrArg (fun q:Charge X Int=>q.atSite (F.go (pt k))) same
 change (bank pt).atSite (F.back (F.go (pt k)))=(bank pt).atSite (F.go (pt k)) at h
 rw [F.left,common pt inj] at h;exact (only pt inj k _).mp h.symm
#print axioms only
#print axioms fixes
end LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Rods
