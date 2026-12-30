import LQG.Geometry.TetraShapeMagnetic
/-! Derive unnormalized experimental readouts over every real/imaginary
amplitude pair of the four-spin Gauss space. The measured forms are
finite sums in the 16-component magnetic basis, including off-diagonal
matrix elements (the oriented channel reads the imaginary coherence). -/
namespace LQG.Geometry.TetraShapePolarization
open Lean.Grind
open LQG.Geometry.CoherentMatchingTensor LQG.Geometry.TetraShapeMagnetic
variable {R:Type} [CommRing R]
attribute [local instance] Ring.intCast Semiring.natCast

def sumF {I:Type} (xs:List I) (f:I→R) := (xs.map f).sum
theorem sum_lin {I:Type} (xs:List I) (c d:R) (f h:I→R) :
    sumF xs (fun x=>c*f x+d*h x)=c*sumF xs f+d*sumF xs h := by
  induction xs with
  | nil=>simp [sumF];grind
  | cons x xs ih=>simp only [sumF,List.map_cons,List.sum_cons] at ih ⊢;grind
def ip (f h:Nat→R) := sumF (List.range 16) (fun p=>f p*h p)
def packet (a b:R) (p:Nat) := a*(S p:R)+b*(T p:R)
def actR (O:Ob) (f:Nat→R) (p:Nat) : R := match O with
  | .identity=>f p | .pair u v=>f p-f (swap p u v) | .orient=>f (cyc p)-f (ant p)
def measured (O:Ob) (a b c d:R) := ip (packet a b) (actR O (packet c d))
def applyRow (E:Int×Int×Int×Int) (a b c d:R) := a*c*(E.1:R)+a*d*(E.2.1:R)+b*c*(E.2.2.1:R)+b*d*(E.2.2.2:R)

theorem true_projector (f:Nat→R) (p:Nat) (hp:p<16) :
    2*sumF (List.range 16) (fun q=>(K p q:R)*f q)=
      packet (3*ip (fun q=>(S q:R)) f) (ip (fun q=>(T q:R)) f) p := by
  let L:=List.range 16
  have h:L.map (fun q=>(2:R)*((K p q:R)*f q))=
    L.map (fun q=>3*(S p:R)*((S q:R)*f q)+(T p:R)*((T q:R)*f q)) := by
    apply List.map_congr_left;intro q hq
    have hh:=congrArg (fun z:Int=>(z:R)) (entry_complete p q hp (List.mem_range.mp hq));grind
  have e:=congrArg (fun l:List R=>l.sum) h
  have z:sumF L (fun q=>(2:R)*((K p q:R)*f q))=2*sumF L (fun q=>(K p q:R)*f q) :=
    TwoRayCoherentIntertwiner.sum_out_factor _ _ _
  change sumF L _=sumF L _ at e
  rw [z,sum_lin] at e
  unfold packet ip;dsimp only [L] at e;grind

theorem eval_row (O:Ob) (a b c d:R) : measured O a b c d=applyRow (row O) a b c d := by
  let L:=List.range 16
  have lin:∀p,actR O (packet c d) p=c*(act O S p:R)+d*(act O T p:R) := by
    intro p;cases O <;> simp [actR,act,packet,Ring.intCast_sub] <;> grind
  have gram_cast (f g:Nat→Int) :
      sumF L (fun p=>(f p:R)*(act O g p:R))=(gram O f g:R) := by
    have hh:=sum_int_cast (R:=R) (L.map (fun p=>f p*act O g p))
    simpa [sumF,L,gram,List.map_map,Function.comp_def,Ring.intCast_mul] using hh
  have split (f:Nat→Int) : sumF L (fun p=>(f p:R)*actR O (packet c d) p)=
      c*(gram O f S:R)+d*(gram O f T:R) := by
    have e:(fun p=>(f p:R)*actR O (packet c d) p)=
      fun p=>c*((f p:R)*(act O S p:R))+d*((f p:R)*(act O T p:R)) := by
      funext p;rw [lin];grind
    rw [e,sum_lin,gram_cast,gram_cast]
  have e:(fun p=>packet a b p*actR O (packet c d) p)=fun p=>a*((S p:R)*actR O (packet c d) p)+
    b*((T p:R)*actR O (packet c d) p) := by funext p;unfold packet;grind
  change sumF L (fun p=>packet a b p*actR O (packet c d) p)=_
  rw [e,sum_lin,split,split];unfold applyRow row;grind

structure State (R:Type) where
  x:R
  xi:R
  y:R
  yi:R
def X (z:State R) := z.x^2+z.xi^2
def Y (z:State R) := z.y^2+z.yi^2
def C (z:State R) := z.x*z.y+z.xi*z.yi
def D (z:State R) := z.x*z.yi-z.xi*z.y
def realRead (O:Ob) (z:State R) := measured O z.x z.y z.x z.y+measured O z.xi z.yi z.xi z.yi
def imagRead (O:Ob) (z:State R) := measured O z.x z.y z.xi z.yi-measured O z.xi z.yi z.x z.y

/-- Pair readouts in this equality are doubled singlet probabilities,
orientation readout is four times the signed Q expectation. All are
unnormalized by H. Multiplication by i changes imaginary-part sign. -/
theorem all_readings (z:State R) :
    realRead .identity z=4*X z+12*Y z ∧ realRead (.pair 0 1) z=8*X z ∧
    realRead (.pair 1 2) z=2*X z-12*C z+18*Y z ∧
    realRead (.pair 0 2) z=2*X z+12*C z+18*Y z ∧
    -imagRead .orient z=24*D z := by
  have h:=actual_grams
  simp only [realRead,imagRead,eval_row,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,
    applyRow,X,Y,C,D];repeat (first | apply And.intro | grind)

#print axioms true_projector
#print axioms all_readings
end LQG.Geometry.TetraShapePolarization
