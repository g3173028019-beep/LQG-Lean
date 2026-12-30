import LQG.Geometry.LabeledPauliEdges
import LQG.Geometry.CutPairRows
/-! L is the actual sum of doubled singlet projectors on all internal
unordered pairs, hence L=m(m+2)I/4−J_S². Marking a definite singlet at
two sites reduces the remaining sum to the smaller genuine spin system
with a fixed shift by m, independent of its entanglement with spectators. -/
namespace LQG.Geometry.CollectivePairShift
open Lean.Grind
open LQG.Geometry.LabeledPauliEdges LQG.Geometry.CutBondCrossings
open LQG.Geometry.PacketRelabeling LQG.Geometry.CutPairRows
variable {A R:Type} [DecidableEq A] [CommRing R]
attribute [local instance] Semiring.natCast Ring.intCast

def L : List A→Wf A R→Wf A R
  | [],_,_=>0
  | p::t,f,s=>(t.map (fun q=>anti p q f s)).sum+L t f s

theorem anti_add (a b:A) (f g:Wf A R) (s:Config A) :
    anti a b (fun z=>f z+g z) s=anti a b f s+anti a b g s := by unfold anti;grind
theorem anti_scale (a b:A) (c:R) (f:Wf A R) (s:Config A) :
    anti a b (fun z=>c*f z) s=c*anti a b f s := by unfold anti;grind
theorem anti_many {T:Type} (a b:A) (v:List T) (f:T→Wf A R) (s:Config A) :
    anti a b (fun z=>(v.map (fun j=>f j z)).sum) s=(v.map (fun j=>anti a b (f j) s)).sum := by
  induction v with
  | nil => simp [anti];grind
  | cons h t ih => simp only [List.map_cons,List.sum_cons,anti_add,ih]

theorem L_add (v:List A) (f g:Wf A R) (s:Config A) :
    L v (fun z=>f z+g z) s=L v f s+L v g s := by
  induction v with
  | nil => simp [L];grind
  | cons h t ih => simp only [L,anti_add,sum_pieces,ih];grind
theorem L_many {T:Type} (v:List A) (t:List T) (f:T→Wf A R) (s:Config A) :
    L v (fun z=>(t.map (fun j=>f j z)).sum) s=(t.map (fun j=>L v (f j) s)).sum := by
  induction t with
  | nil =>
    simp
    induction v with
    | nil => rfl
    | cons h t ih => simp only [L,anti,Semiring.zero_mul];simp [ih,const_sum];grind
  | cons h t ih => simp only [List.map_cons,List.sum_cons,L_add,ih]

theorem perm_sum {u v:List R} (h:u.Perm v) : u.sum=v.sum := by
  induction h with
  | nil => rfl
  | cons a h ih => simp [ih]
  | swap a b t => simp;grind
  | trans _ _ i1 i2 => exact i1.trans i2

theorem L_perm {u v:List A} (h:u.Perm v) (f:Wf A R) (s:Config A) : L u f s=L v f s := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [L,ih,perm_sum (h.map (fun q=>anti a q f s))]
  | swap a b t => simp [L,anti_sym a b];grind
  | trans _ _ i1 i2 => exact i1.trans i2

theorem separated (v:List A) {a b:A} (ha:a∉v) (hb:b∉v) (f:Wf A R) (s:Config A) :
    L v (anti a b f) s=anti a b (L v f) s := by
  induction v with
  | nil => simp [L,anti];grind
  | cons h t ih =>
    have ha':a≠h ∧ a∉t := by simpa using ha
    have hb':b≠h ∧ b∉t := by simpa using hb
    have hm:t.map (fun k=>anti h k (anti a b f) s)=t.map (fun k=>anti a b (anti h k f) s) := by
      apply List.map_congr_left
      intro k hk;exact (anti_disjoint ha'.1 (fun e=>ha'.2 (e.symm ▸ hk))
        hb'.1 (fun e=>hb'.2 (e.symm ▸ hk)) f s).symm
    simp only [L,hm,ih ha'.2 hb'.2,anti_add,anti_many]

theorem leading (a b:A) (t:List A) (hab:a≠b) (ha:a∉t) (hb:b∉t) (f:Wf A R) (s:Config A) :
    L (a::b::t) (anti a b f) s=anti a b (L t f) s+((t.length:R)+2)*anti a b f s := by
  have hm:t.map (fun k=>anti a k (anti a b f) s+anti b k (anti a b f) s)=
      t.map (fun _=>anti a b f s) := by
    apply List.map_congr_left;intro k hk
    exact arm_collapse s hab (fun e=>ha (e.symm ▸ hk)) (fun e=>hb (e.symm ▸ hk)) f
  have hs:=congrArg List.sum hm
  rw [sum_pieces,const_sum] at hs
  simp only [L,List.map_cons,List.sum_cons,anti_squared,separated t ha hb];grind

theorem single_shift (v:List A) (hn:v.Nodup) (j:A×A×List A) (hj:j∈pairs v) (f:Wf A R) (s:Config A) :
    L v (anti j.1 j.2.1 f) s = anti j.1 j.2.1 (L j.2.2 f) s+(v.length:R)*anti j.1 j.2.1 f s := by
  have hp:=pairs_perm v j hj
  have hnd:=hp.nodup_iff.mp hn
  simp only [List.nodup_cons,List.mem_cons,_root_.not_or] at hnd
  have hlen:=hp.length_eq
  rw [L_perm hp,leading _ _ _ hnd.1.1 hnd.1.2 hnd.2.1,hlen]
  simp only [List.length_cons,Semiring.natCast_succ];grind

#print axioms single_shift
end LQG.Geometry.CollectivePairShift
