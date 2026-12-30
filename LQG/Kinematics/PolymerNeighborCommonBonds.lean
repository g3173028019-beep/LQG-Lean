import LQG.Kinematics.PolymerNeighborShapeSpace
/-! From two actual four-vertex cells to nine distinct primal bonds.
Three shared bonds have coherent *sums* of the noncommuting local
geometric weights; six private bonds retain their local coefficients. -/
namespace LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor
open Lean.Grind Matter Matter.Detours.Rig Window.Weyl
variable {C K X:Type} [CommRing C] [CommRing K] [DecidableEq X]
inductive Site | a | b | c | north | south deriving DecidableEq
inductive Bond5 | ab | ac | bc | an | bn | cn | as_ | bs | cs deriving DecidableEq
def nine:List Bond5:=[.ab,.ac,.bc,.an,.bn,.cn,.as_,.bs,.cs]
def land (side:Bool):Vertex→Site
 | .a=>.a | .b=>.b | .c=>.c | .d=>if side then .south else .north
def stretch (side:Bool):Edge→Bond5
 | .ab=>.ab | .ac=>.ac | .bc=>.bc | .ad=>if side then .as_ else .an
 | .bd=>if side then .bs else .bn | .cd=>if side then .cs else .cn
def tips:Bond5→Site×Site
 | .ab=>(.a,.b) | .ac=>(.a,.c) | .bc=>(.b,.c) | .an=>(.a,.north)
 | .bn=>(.b,.north) | .cn=>(.c,.north) | .as_=>(.a,.south) | .bs=>(.b,.south) | .cs=>(.c,.south)
theorem compatible (s:Bool)(e:Edge):
 tips (stretch s e)=(land s (ends e).1,land s (ends e).2):=by cases s <;> cases e <;> rfl
theorem same_bond (e j:Edge):stretch false e=stretch true j ↔ e=j ∧ e∈[.ab,.ac,.bc]:=by
 cases e <;> cases j <;> decide
def weights (q:Q C):Bond5→Q C
 | .ab=>plusQ (lAct .ab q) (rAct .ab q) | .ac=>plusQ (lAct .ac q) (rAct .ac q)
 | .bc=>plusQ (lAct .bc q) (rAct .bc q)
 | .an=>lAct .ad q | .bn=>lAct .bd q | .cn=>lAct .cd q
 | .as_=>rAct .ad q | .bs=>rAct .bd q | .cs=>rAct .cd q
def metricQ (s:Scalars C):Fiber (Q C) C where
 negative:=fun q=>⟨-q.aa,-q.ab,-q.ba,-q.bb⟩
 pair:=pairInner s
 neg_pair:=by intro u v;dsimp [pairInner,inner1];simp only [s.neg];grind
def mark5 (p:Site→X):List X:=[p .a,p .b,p .c,p .north,p .south]
theorem mem5 (p:Site→X)(i:Site):p i∈mark5 p:=by cases i <;> simp [mark5]
abbrev Orient:=Bond5×Bool
def sndpt (q:Orient):Site:=if q.2 then (tips q.1).1 else (tips q.1).2
def fstpt (q:Orient):Site:=if q.2 then (tips q.1).2 else (tips q.1).1
theorem unequal (i:Orient):fstpt i≠sndpt i:=by obtain ⟨b,t⟩:=i;cases b <;> cases t <;> decide
theorem ordered_unique (i j:Orient)(h:fstpt i=fstpt j)(k:sndpt i=sndpt j):i=j:=by
 obtain ⟨a,p⟩:=i;obtain ⟨b,q⟩:=j;cases a <;> cases b <;> cases p <;> cases q <;> first | rfl | contradiction
variable (p:Site→X)(inj:∀i j,p i=p j→i=j)(m:Motion X→Prop)
def arrow5 (i:Orient):Arrow (mark5 p):=
 ⟨p (fstpt i),p (sndpt i),mem5 p _,mem5 p _,fun eq=>unequal i (inj _ _ eq)⟩
theorem arrow_compare (i j:Orient):arrow5 p inj i=arrow5 p inj j ↔ i=j:=by
 constructor
 · intro h;apply ordered_unique
   · exact inj _ _ (congrArg Arrow.tail h)
   · exact inj _ _ (congrArg Arrow.head h)
 · intro h;rw [h]
def charge5 (t:K)(o:Basis (mark5 p) m K)(i:Option Orient):Basis (mark5 p) m K:=
 carrier (mark5 p) m t o (i.map (arrow5 p inj))
theorem sees (t:K)(nz:t≠0)(sg:t≠ -t)(o:Basis (mark5 p) m K)(i j:Option Orient):
 charge5 p inj m t o i=charge5 p inj m t o j ↔ i=j:=by
 unfold charge5;rw [index_exact (mark5 p) m t nz sg o];cases i <;> cases j <;> simp [arrow_compare]
def arrows5:List Orient:=nine.map (fun b=>(b,false))++nine.map (fun b=>(b,true))
def labs:List (Option Orient):=none::arrows5.map some
theorem labs_ok:labs.Nodup:=by decide
def amp5 (d q:Q C):Option Orient→Q C
 | none=>d | some r=>weights q r.1
def bipyramid (t:K)(o:Basis (mark5 p) m K)(d q:Q C):List (Basis (mark5 p) m K×Q C):=
 labs.map fun i=>(charge5 p inj m t o i,amp5 d q i)
def variance (s:Scalars C)(q:Q C):C:=2*fold nine (fun r=>pairInner s (weights q r) (weights q r))
theorem output [DecidableEq (Basis (mark5 p) m K)](s:Scalars C)(t:K)(nz:t≠0)(sg:t≠ -t)
 (o:Basis (mark5 p) m K)(d q:Q C):
 let v:=bipyramid p inj m t o d q
 amplitude (metricQ s) v v=pairInner s d d+variance s q:=by
 classical
 change amplitude _ _ _=_;unfold amplitude bipyramid;rw [mapped]
 have diag (i:Option Orient)(hi:i∈labs):fold (labs.map (fun j=>(charge5 p inj m t o j,amp5 d q j)))
   (fun y=>if charge5 p inj m t o i=y.1 then pairInner s (amp5 d q i) y.2 else 0)=pairInner s (amp5 d q i) (amp5 d q i):=by
   rw [mapped,congr_fold labs _ (fun j=>if i=j then pairInner s (amp5 d q i) (amp5 d q j) else 0)
     (by intro j _;simp only [sees p inj m t nz sg o])]
   rw [one_site labs labs_ok i _];simp [hi]
 dsimp only [metricQ];rw [congr_fold labs _ _ diag]
 dsimp only [labs,fold,amp5];rw [mapped];unfold arrows5;rw [fold_join,mapped,mapped]
 dsimp only [amp5,variance];grind
#print axioms same_bond
#print axioms sees
#print axioms output
end LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor
