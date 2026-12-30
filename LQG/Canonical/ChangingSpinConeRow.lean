import LQG.Canonical.ChangingSpinConeWords
import LQG.Canonical.ChangingSpinPowerFront
/-! Formal row-level identification of the rooted pencil implementation
with the original ordered-word operator, including physical parent,
both signed daughters, and the Dirichlet boundary. This is stronger
than a cardinality or endpoint-spin identification. -/
namespace LQG.Canonical.ConePencil
open Lean.Grind Std
abbrev Word:=List Bool
def prepend (p:Word) (b:Bool):Word:=b::p
variable {K S:Type} [CommRing K]
def localParent (a:Word→Bool→K) (f:Word→K) (base:Word):Word→K
  | []=>0
  | b::p=>a (p++base) b * f (p++base)
def localRow (x:Word→K) (a:Word→Bool→K) (f:Word→K) (base p:Word):K:=
  let v:=p++base
  x v*f v-(a v true*f (true::v)+a v false*f (false::v))-localParent a f base p
def coordinate (f:Word→K) (base:Word) : V m→K := fun p=>f (word p++base)
private theorem moved (f:Word→K) (base:Word) (b:Bool) (p:V m):
    coordinate f base (.child b p)=coordinate f (b::base) p := by
  simp [coordinate,word,List.append_assoc]
private theorem parent_extend (a:Word→Bool→K) (f:Word→K) (base:Word) (b:Bool) (p:V m) :
    localParent a f base (word p ++ [b])=localParent a f (b::base) (word p)+spike (a base b*f base) p:=by
  cases p with
  | root=>simp [word,localParent,spike];grind
  | child c q=>
    simp only [spike,word]
    cases word q with
    | nil=>simp [localParent];grind
    | cons t ts=>simp [localParent,List.append_assoc];grind

theorem exact_local_row (x:Word→K) (a:Word→Bool→K) (f:Word→K)
    (m:Nat) (base:Word) (h:∀w:Word,m<w.length→f (w++base)=0) (p:V m):
    pencil prepend x a m base (coordinate f base) p=localRow x a f base (word p) := by
  induction m generalizing base with
  | zero=>
    cases p
    have v:=h [true] (by decide)
    have u:=h [false] (by decide)
    simp only [List.cons_append,List.nil_append] at u v
    simp only [pencil,coordinate,word,List.nil_append,localRow,localParent,v,u];grind
  | succ m ih=>
    cases p with
    | root=>simp only [pencil,coordinate,word,List.nil_append,localRow,localParent,
        List.cons_append];grind
    | child b p=>
      have hcut(w:Word)(hw:m<w.length):f (w++b::base)=0:=by
        simpa [List.append_assoc] using h (w++[b]) (by simp;omega)
      have e:=ih (b::base) hcut p
      change pencil prepend x a m (b::base) (fun q=>coordinate f base (.child b q)) p-
        spike (a base b*coordinate f base V.root) p=_
      rw [funext (moved f base b),e]
      change localRow x a f (b::base) (word p)-spike (a base b*f base) p=localRow x a f base (word p++[b])
      simp only [localRow,parent_extend,List.append_assoc,List.cons_append,List.nil_append];grind

theorem pull_labels (next:S→Bool→S) (x:S→K) (a:S→Bool→K)
    (label:Word→S) (step:∀p b,label (b::p)=next (label p) b)
    (m:Nat) (base:Word) (f:V m→K) (p:V m) :
    pencil next x a m (label base) f p=
    pencil prepend (fun q=>x (label q)) (fun q b=>a (label q) b) m base f p := by
  induction m generalizing base with
  | zero=>cases p;rfl
  | succ m ih=>cases p with
    | root=>rfl
    | child b p=>simp only [pencil,prepend,←step,ih]

/-- For a wave supported in the physical ball, its finite-pencil row is
literally the corresponding full word row (zI−H). -/
theorem full_word_row (next:S→Bool→S) (x:S→K) (a:S→Bool→K)
    (label:Word→S) (step:∀p b,label (b::p)=next (label p) b)
    (m:Nat)(f:Word→K)(h:∀w:Word,m<w.length→f w=0)(p:V m):
    pencil next x a m (label []) (coordinate f []) p=
    localRow (fun q=>x (label q)) (fun q b=>a (label q) b) f [] (word p) := by
  rw [pull_labels next x a label step]
  exact exact_local_row _ _ _ _ _ (by simpa using h) p
#print axioms exact_local_row
#print axioms full_word_row
end LQG.Canonical.ConePencil
