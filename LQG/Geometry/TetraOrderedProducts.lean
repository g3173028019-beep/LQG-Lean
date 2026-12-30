import LQG.Geometry.TetraShapeRealization
/-! Direct finite magnetic readings of ordered (not symmetrized) products
of face measurements. Obtain their imaginary part and covariance without
inserting a formal effective two-level matrix by assumption. -/
namespace LQG.Geometry.TetraOrderedProducts
open Lean.Grind
open LQG.Geometry.TetraShapeMagnetic LQG.Geometry.TetraShapePolarization
open LQG.Geometry.CoherentMatchingTensor
variable {R:Type} [CommRing R]
attribute [local instance] Ring.intCast Semiring.natCast

def word : List Ob→(Nat→Int)→Nat→Int
  | [],f=>f | O::w,f=>act O (word w f)
def wordR : List Ob→(Nat→R)→Nat→R
  | [],f=>f | O::w,f=>actR O (wordR w f)
def gsum (w:List Ob) (f g:Nat→Int) := ((List.range 16).map (fun p=>f p*word w g p)).sum
def rows (w:List Ob) := (gsum w S S,gsum w S T,gsum w T S,gsum w T T)
def realWord (w:List Ob) (v:State R) :=
  ip (packet v.x v.y) (wordR w (packet v.x v.y))+ip (packet v.xi v.yi) (wordR w (packet v.xi v.yi))
def imagWord (w:List Ob) (v:State R) :=
  ip (packet v.x v.y) (wordR w (packet v.xi v.yi))-ip (packet v.xi v.yi) (wordR w (packet v.x v.y))
def a : Ob:=.pair 0 1
def b : Ob:=.pair 1 2

theorem linear (w:List Ob) (c d:R) (f h:Nat→Int) (p:Nat) :
    wordR w (fun q=>c*(f q:R)+d*(h q:R)) p=c*(word w f p:R)+d*(word w h p:R) := by
  induction w generalizing p with
  | nil=>rfl
  | cons O w ih=>cases O <;> simp only [word,wordR,act,actR,Ring.intCast_sub,ih] <;> grind

theorem matrix (w:List Ob) (u v x y:R) : ip (packet u v) (wordR w (packet x y))=applyRow (rows w) u v x y := by
  let L:=List.range 16
  have calcGram (f g:Nat→Int) : sumF L (fun q=>(f q:R)*(word w g q:R))=(gsum w f g:R) := by
    have hh:=sum_int_cast (R:=R) (L.map (fun p=>f p*word w g p))
    simpa [L,gsum,sumF,List.map_map,Function.comp_def,Ring.intCast_mul] using hh
  have oneRow (f:Nat→Int) : sumF L (fun q=>(f q:R)*wordR w (packet x y) q)=
      x*(gsum w f S:R)+y*(gsum w f T:R) := by
    have e:(fun q=>(f q:R)*wordR w (packet x y) q)=
      fun q=>x*((f q:R)*(word w S q:R))+y*((f q:R)*(word w T q:R)) := by
      funext q;unfold packet;rw [linear];grind
    rw [e,sum_lin,calcGram,calcGram]
  change sumF L (fun q=>packet u v q*wordR w (packet x y) q)=_
  have e:(fun p=>packet u v p*wordR w (packet x y) p)=fun p=>u*((S p:R)*wordR w (packet x y) p)+
    v*((T p:R)*wordR w (packet x y) p) := by funext p;unfold packet;grind
  rw [e,sum_lin,oneRow,oneRow];unfold applyRow rows;grind

theorem actual_words : rows [a,a]=(16,0,0,0) ∧ rows [b,b]=(4,-12,-12,36) ∧
     rows [a,b]=(4,-12,0,0) ∧ rows [b,a]=(4,0,-12,0) := by decide

/-- As a,b denote doubled pair projectors all entries here carry a factor
four relative to probabilities. The ordered imaginary part is nonzero;
reversing the two measurements changes its sign. -/
theorem physical_words (z:State R) :
    realWord [a,a] z=2*realRead a z ∧ realWord [b,b] z=2*realRead b z ∧
    realWord [a,b] z=4*X z-12*C z ∧ imagWord [a,b] z= -12*D z ∧
    realWord [b,a] z=4*X z-12*C z ∧ imagWord [b,a] z=12*D z := by
  have h:=actual_words;have g:=all_readings z
  change _ ∧ realRead a z=8*X z ∧ realRead b z=_ ∧ _ at g
  simp only [g.2.1,g.2.2.1,realWord,imagWord,matrix,h.1,h.2.1,h.2.2.1,h.2.2.2,
    applyRow,X,Y,C,D];grind

#print axioms physical_words
end LQG.Geometry.TetraOrderedProducts
