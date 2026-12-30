import LQG.Kinematics.PolymerNeighborHeraldedReadout
/-! Final detector projects onto a moved **scalar charge** only. The
gravitational fiber is untouched, including its possible entanglement. -/
namespace LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Herald
open Lean.Grind Matter
variable {C K X:Type} [CommRing C] [CommRing K] [DecidableEq X]
theorem inverse_shift (M:List X)(m:Motion X→Prop)(a:Arrow M)(t:K)(o:Basis M m K):
 channel M m (rev M a) t (channel M m a t o)=o:=by
 change localU M m a.tail a.tail_mem t (localU M m a.head a.head_mem (-t)
  (localU M m a.head a.head_mem t (localU M m a.tail a.tail_mem (-t) o)))=o
 rw [local_comp M m a.head a.head_mem,show -t+t=0 from by grind,local_zero,
     local_comp,show t+ -t=0 from by grind,local_zero]
variable (p:Site→X)(inj:∀i j,p i=p j→i=j)(m:Motion X→Prop)
def markClick [DecidableEq (Basis (mark5 p) m K)](o:Basis (mark5 p) m K):
 (Basis (mark5 p) m K×Q C)→(Basis (mark5 p) m K×Q C):=
 fun v=>(v.1,if v.1=o then zeroQ else v.2)
theorem selected [DecidableEq (Basis (mark5 p) m K)](t:K)(nz:t≠0)(sg:t≠ -t)
 (o:Basis (mark5 p) m K)(q:Q C):
 (packet p inj m t o q).map (markClick p m o)=bipyramid p inj m t o zeroQ q:=by
 rw [recovers];unfold bipyramid;rw [List.map_map]
 apply congrArg (fun f=>labs.map f);funext i
 cases i with
 | none=>simp [Function.comp_apply,markClick,charge5,carrier,amp5]
 | some k=>
   have h:charge5 p inj m t o (some k)≠o:=by
     intro eq;have bad:(some k:Option Orient)=none:=(sees p inj m t nz sg o (some k) none).mp eq;cases bad
   simp [Function.comp_apply,markClick,h,amp5]
theorem click_gram [DecidableEq (Basis (mark5 p) m K)](s:Scalars C)(t:K)(nz:t≠0)(sg:t≠ -t)
 (o:Basis (mark5 p) m K)(q:Q C):
 let click:=(packet p inj m t o q).map (markClick p m o)
 amplitude (metricQ s) click click=variance s q:=by
 change amplitude _ _ _=_;rw [selected p inj m t nz sg,output p inj m s t nz sg]
 dsimp [zeroQ,pairInner,inner1];simp only [s.zero];grind
#print axioms inverse_shift
#print axioms selected
#print axioms click_gram
end LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Herald
