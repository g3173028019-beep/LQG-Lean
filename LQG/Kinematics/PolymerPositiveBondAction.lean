import LQG.Kinematics.PolymerBondGradientVariance
/-! Actual positive link operator (U_y−U_x)†(U_y−U_x), not only
an assumed diagonal covariance. Shows its two nontrivial transitions
are exactly the two oriented dipoles; different refinement bond sets
give zero interference even when their vertex sets overlap. -/
namespace LQG.Kinematics.Polymer.Bond
open Lean.Grind Matter.Detours.Rig
variable {X K C:Type} [DecidableEq X] [CommRing K] [CommRing C]
variable (M:List X)(m:Motion X→Prop)
theorem local_comp (x:X)(hx:x∈M)(s t:K)(o:Basis M m K):
 localU M m x hx s (localU M m x hx t o)=localU M m x hx (s+t) o:=by
 induction o using Quot.inductionOn with
 | h c=>change Quot.mk _ (pointShift x s (pointShift x t c))=Quot.mk _ (pointShift x (s+t) c);rw [shift_add]
theorem local_zero (x:X)(hx:x∈M)(o:Basis M m K):localU M m x hx 0 o=o:=by
 induction o using Quot.inductionOn with
 | h c=>change Quot.mk _ (pointShift x 0 c)=Quot.mk _ c;rw [shift_zero]
theorem local_comm (x y:X)(hx:x∈M)(hy:y∈M)(s t:K)(o:Basis M m K):
 localU M m x hx s (localU M m y hy t o)=localU M m y hy t (localU M m x hx s o):=by
 induction o using Quot.inductionOn with
 | h c=>
   change Quot.mk _ (pointShift x s (pointShift y t c))=Quot.mk _ (pointShift y t (pointShift x s c))
   congr 1;apply Charge.ext;intro z;by_cases u:z=x <;> by_cases v:z=y <;> simp [pointShift,u,v] <;> grind
def gramAction (a:Arrow M)(s:K)(o:Basis M m K):List (Basis M m K × C):=
 [(localU M m a.head a.head_mem (-s) (localU M m a.head a.head_mem s o),1),
  (localU M m a.tail a.tail_mem (-s) (localU M m a.tail a.tail_mem s o),1),
  (localU M m a.tail a.tail_mem (-s) (localU M m a.head a.head_mem s o),-1),
  (localU M m a.head a.head_mem (-s) (localU M m a.tail a.tail_mem s o),-1)]
theorem actual_bond (a:Arrow M)(s:K)(o:Basis M m K):gramAction (C:=C) M m a s o=
 [(o,1),(o,1),(channel M m a s o,-1),(channel M m (rev M a) s o,-1)]:=by
 unfold gramAction;rw [local_comp,local_comp,show -s+s=0 from by grind,local_zero,local_zero,
  local_comm M m a.tail a.head a.tail_mem a.head_mem (-s) s,
  local_comm M m a.head a.tail a.head_mem a.tail_mem (-s) s];rfl
def excited (s:K)(o:Basis M m K)(l:List (Arrow M))(w:Arrow M→C):List (Basis M m K × C):=
 l.map (fun a=>(channel M m a s o,-w a))
theorem disjoint_levels (S:Matter.Scalars C)[DecidableEq (Basis M m K)]
 (s:K)(nz:s≠0)(sg:s≠ -s)(o:Basis M m K)(l h:List (Arrow M))(v w:Arrow M→C)
 (edge_disj:∀a∈l,∀b∈h,a≠b):
 amplitude S (fun (_:Nat) z=>z) (excited M m s o l v) (excited M m s o h w) 0=0:=by
 unfold amplitude excited;rw [mapped]
 have row (a:Arrow M)(ha:a∈l):fold (List.map (fun b=>(channel M m b s o,-w b)) h)
   (fun y=>if channel M m a s o=y.1 then S.bar (-v a)*y.2 else 0)=0:=by
   rw [mapped];rw [congr_fold h _ (fun _=>0) (by intro b hb
                                                 exact if_neg (fun e=>edge_disj a ha b hb ((same_arrow M m s nz sg o _ _).mp e))),fold_nil]
 exact (congr_fold l _ (fun _=>0) row).trans (fold_nil l)
#print axioms actual_bond
#print axioms disjoint_levels
end LQG.Kinematics.Polymer.Bond
