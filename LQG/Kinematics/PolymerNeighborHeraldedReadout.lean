import LQG.Kinematics.PolymerNeighborUnitaryPulses
import LQG.Kinematics.PolymerTetrahedralPositiveCell
/-! Exact postselected measurement: uniform control on 96 explicit
unitaries, project the control back, read only a scalar charge label.
The gravitational magnetic state need not be directly measured. -/
namespace LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Herald
open Lean.Grind Matter
variable {C K X:Type} [CommRing C] [CommRing K] [DecidableEq X]
inductive Pulse | idle | swap (side:Bool)(k:Dir) | minus (side:Bool)(k:Dir) deriving DecidableEq
def trio (s:Bool)(k:Dir):List Pulse:=[.swap s k,.swap s k,.minus s k]
def allPulses:List Pulse:=List.replicate 24 .idle ++ oriented.flatMap (trio false) ++ oriented.flatMap (trio true)
theorem population:allPulses.length=96:=by decide
def endpoint:Pulse→Option Orient
 | .idle=>none | .swap s k | .minus s k=>some (stretch s k.1,k.2)
def group (i:Option Orient):List Pulse:=
 match i with
 | none=>List.replicate 24 .idle
 | some (e,t)=>match e with
   | .ab=>trio false (.ab,t)++trio true (.ab,t) | .ac=>trio false (.ac,t)++trio true (.ac,t)
   | .bc=>trio false (.bc,t)++trio true (.bc,t) | .an=>trio false (.ad,t)
   | .bn=>trio false (.bd,t) | .cn=>trio false (.cd,t) | .as_=>trio true (.ad,t)
   | .bs=>trio true (.bd,t) | .cs=>trio true (.cd,t)
theorem exact_list (i:Option Orient):allPulses.filter (fun b=>decide (endpoint b=i))=group i:=by
 cases i with | none=>decide | some q=>obtain ⟨e,t⟩:=q;cases e <;> cases t <;> decide
def act (g:Q C):Pulse→Q C
 | .idle=>g | .swap side k=>exch side k.1 g | .minus _ _=>timesQ (-1) g
def zeroQ:Q C:=⟨0,0,0,0⟩
def total (g:Q C):List Pulse→Q C
 | []=>zeroQ | a::b=>plusQ (act g a) (total g b)
theorem join (q:Q C)(l r:List Pulse):total q (l++r)=plusQ (total q l) (total q r):=by
 induction l with
 | nil=>dsimp only [List.nil_append,total];apply Q.ext <;> dsimp [plusQ,zeroQ] <;> grind
 | cons x l ih=>dsimp only [List.cons_append,total];rw [ih];apply Q.ext <;> dsimp [plusQ] <;> grind
theorem group_trio (q:Q C)(b:Bool)(j:Dir):total q (trio b j)=mixAct b j.1 q:=by
 dsimp only [trio,total,act]
 have h:plusQ (timesQ (-1) q) zeroQ=timesQ (-1) q:=by apply Q.ext <;> dsimp [plusQ,zeroQ] <;> grind
 rw [h,triplet]
theorem repeat_idle (q:Q C)(n:Nat):total q (List.replicate n .idle)=timesQ (Window.val n) q:=by
 induction n with
 | zero=>apply Q.ext <;> dsimp [total,zeroQ,timesQ,Window.val,Matter.Binary.countK] <;> grind
 | succ n ih=>
   rw [List.replicate_succ,total,ih]
   apply Q.ext <;> dsimp [act,plusQ,timesQ,Window.val,Matter.Binary.countK] <;> grind
def data (q:Q C)(i:Option Orient):Q C:=total q (allPulses.filter (fun b=>decide (endpoint b=i)))
theorem counted (q:Q C)(i:Option Orient):data q i=amp5 (timesQ 24 q) q i:=by
 unfold data;rw [exact_list];cases i with
 | none=>change total q (List.replicate 24 .idle)=timesQ 24 q;rw [repeat_idle]
         have h:(Window.val 24:C)=24:=by dsimp [Window.val,Matter.Binary.countK];grind
         rw [h]
 | some x=>obtain ⟨j,t⟩:=x;cases j <;> dsimp only [group,amp5,weights] <;> simp only [join,group_trio] <;> rfl
/- The measured matrix element of the uniform control state has factor
1/96 times this *coherent* sum (one 1/√96 from each end), not 96
independent stochastic pulses. -/
variable (p:Site→X)(inj:∀i j,p i=p j→i=j)(m:Motion X→Prop)
def packet (t:K)(o:Basis (mark5 p) m K)(q:Q C):List (Basis (mark5 p) m K×Q C):=
 labs.map (fun i=>(charge5 p inj m t o i,data q i))
theorem recovers (t:K)(o:Basis (mark5 p) m K)(q:Q C):
 packet p inj m t o q=bipyramid p inj m t o (timesQ 24 q) q:=by
 unfold packet bipyramid;simp only [counted]
theorem bar24 (s:Scalars C):s.bar (24:C)=24:=by
 have h:(24:C)=12+12:=by grind
 rw [h,s.add,Cell.bar12]
theorem heralded [DecidableEq (Basis (mark5 p) m K)](s:Scalars C)(t:K)(nz:t≠0)(sg:t≠ -t)
 (o:Basis (mark5 p) m K)(q:Q C):
 let v:=packet p inj m t o q
 amplitude (metricQ s) v v=576*pairInner s q q+variance s q:=by
 change amplitude _ _ _=_;rw [recovers,output p inj m s t nz sg]
 dsimp [timesQ,pairInner,inner1];simp only [s.mul,bar24];grind
#print axioms exact_list
#print axioms counted
#print axioms recovers
#print axioms heralded
end LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Herald
