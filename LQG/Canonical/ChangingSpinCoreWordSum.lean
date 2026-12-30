import LQG.Canonical.ChangingSpinComplexThreshold
import LQG.Canonical.ChangingSpinConeWords
/-! Enumeration and zero extension for the real/complex form bridge:
every ordered history of length at most n occurs exactly once, and
*any* physical Finsupp gives such a ball. Equality of the finite sum,
not merely counting or an endpoint-spin surjection. -/
namespace LQG.Canonical.CoreWordSum
open Lean.Grind Std ConePencil SpinForm
def enumerate:(n:Nat)→List (V n)
  | 0=>[.root]
  | n+1=>.root::((enumerate n).map (.child true)++(enumerate n).map (.child false))
theorem covers(n:Nat)(p:V n):p∈enumerate n:=by
  induction p with
  | @root n=>cases n <;>simp [enumerate]
  | child b p ih=>cases b <;>simp [enumerate,ih]
theorem vertex_nodup(n:Nat):(enumerate n).Nodup:=by
  induction n with
  | zero=>simp [enumerate]
  | succ n ih=>
    have map_nd (b:Bool):((enumerate n).map (V.child b)).Nodup:=by
      apply List.pairwise_map.mpr
      exact ih.imp fun {x y} h e=>h (by cases e;rfl)
    rw [enumerate,List.nodup_cons]
    refine ⟨?_,List.nodup_append.mpr ⟨map_nd _,map_nd _,?_⟩⟩
    · simp only [List.mem_append,List.mem_map];grind
    · intro a ha b hb
      obtain ⟨p,_,rfl⟩:=List.mem_map.mp ha;obtain ⟨q,_,rfl⟩:=List.mem_map.mp hb
      intro e;cases e
theorem word_inj(n:Nat){u v:V n}(e:word u=word v):u=v:=by
  have l:(word u).length≤n:=by rw [reversed,List.length_reverse];exact length_le _
  obtain ⟨p,_,uq⟩:=word_unique n (word u) l;exact (uq _ rfl).trans (uq _ e.symm).symm
def words(n:Nat):List (List Bool):=(enumerate n).map word
theorem no_repeat(n:Nat):(words n).Nodup:=List.pairwise_map.mpr ((vertex_nodup n).imp fun {u v} h e=>h (word_inj n e))
theorem word_mem(n:Nat)(w:List Bool):w∈words n ↔ w.length≤n:=by
  unfold words;rw [List.mem_map]
  constructor
  · rintro ⟨p,_,rfl⟩;rw [reversed,List.length_reverse];exact length_le _
  · intro h;obtain ⟨p,rfl,_⟩:=word_unique n w h;exact ⟨p,covers _ _,rfl⟩

variable {A B R:Type}[Field R]
def accum (f:A→R):List A→R | []=>0 | a::as=>f a+accum f as
theorem accum_append(f:A→R)(l t:List A):accum f (l++t)=accum f l+accum f t:=by
  induction l with | nil=>simp only [List.nil_append,accum];grind
                   | cons a l ih=>simp only [List.cons_append,accum,ih];grind
theorem accum_map(f:B→R)(m:A→B)(l:List A):accum f (l.map m)=accum (fun a=>f (m a)) l:=by
  induction l with | nil=>rfl | cons a l ih=>simp only [List.map_cons,accum,ih]
theorem vertex_sum(n:Nat)(f:V n→R):accum f (enumerate n)=pointSum n f:=by
  induction n with
  | zero=>simp only [enumerate,accum,pointSum,Semiring.add_zero]
  | succ n ih=>simp only [enumerate,accum,accum_append,accum_map,ih,pointSum];grind
theorem sum_word(n:Nat)(f:List Bool→R):
    accum f (words n)=pointSum n (fun p=>f (word p)):=by rw [words,accum_map,vertex_sum]
def zeroExtend {K:Type}[OfNat K 0](n:Nat)(f:V n→K)(w:List Bool):K:=
  if h:w.length≤n then f (pack w.reverse n (by simpa using h)) else 0
theorem kept {K:Type}[OfNat K 0](n:Nat)(f:V n→K)(p:V n):zeroExtend n f (word p)=f p:=by
  rw [zeroExtend,dite_eq_left (show (word p).length≤n by rw [reversed,List.length_reverse];exact length_le _)]
  apply congrArg f;apply word_inj n;rw [reversed,decode,List.reverse_reverse]
theorem cut {K:Type}[OfNat K 0](n:Nat)(f:V n→K)(w:List Bool)(h:n<w.length):zeroExtend n f w=0:=by
  rw [zeroExtend,dite_eq_right (by omega)]
#print axioms no_repeat
#print axioms sum_word
#print axioms kept
end LQG.Canonical.CoreWordSum
