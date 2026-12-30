import LQG.Continuum.ClockSpectralCutoff
/-! Canonical rank slots of the actual (unweighted) transfer levels.
The tail estimate is expressed without division over ordered rings;
continuous spectral densities are not substituted for genuine states. -/
namespace LQG.Continuum.ClockSortedTrace
open Std Lean.Grind SpectralTail
attribute [local instance] Semiring.natCast
variable {R:Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R]
def insert (x:R):List R→List R
 | []=>[x] | y::L=>if y≤x then x::y::L else y::insert x L
def sorted:List R→List R | []=>[] | x::L=>insert x (sorted L)
def falling:List R→Prop | []=>True | x::L=>(∀y∈L,y≤x) ∧ falling L
private theorem contains (x y:R)(L:List R):y∈insert x L ↔ y=x ∨ y∈L:=by
 induction L with
 | nil=>simp [insert]
 | cons v r h=>by_cases p:v≤x <;> simp [insert,p,h] <;> grind
theorem sorted_mem (L:List R)(x:R):x∈sorted L ↔ x∈L:=by
 induction L with
 | nil=>rfl
 | cons y ys h=>simp [sorted,contains,h]
private theorem down (x:R)(L:List R)(d:falling L):falling (insert x L):=by
 induction L with
 | nil=>simp [insert,falling]
 | cons y r ih=>
  obtain ⟨H,D⟩:=d
  by_cases p:y≤x
  · simp only [insert,if_pos p,falling]
    refine ⟨?_,H,D⟩;intro z hz;rcases List.mem_cons.mp hz with e|e
    · simpa [e] using p
    · have u:=H z e;grind
  · simp only [insert,if_neg p,falling]
    refine ⟨?_,ih D⟩;intro z hz;rcases (contains x z r).mp hz with e|e
    · subst z;grind
    · exact H z e
theorem order (L:List R):falling (sorted L):=by
 induction L with | nil=>trivial | cons x l h=>exact down x _ h
private theorem insert_trace (x:R)(L:List R)(k:Nat):totalPower k (insert x L)=x^k+totalPower k L:=by
 induction L with
 | nil=>rfl
 | cons y r ih=>by_cases b:y≤x <;> simp only [insert,b,if_true,if_false,totalPower,ih] <;> grind
theorem total_sorted (L:List R)(k:Nat):totalPower k (sorted L)=totalPower k L:=by
 induction L with | nil=>rfl | cons x l h=>simp only [sorted,insert_trace,totalPower,h]
def slot:List R→Nat→R | [],_=>0 | x::_,0=>x | _::xs,n+1=>slot xs n
private theorem selection (L:List R)(k:Nat):slot L k=0 ∨ slot L k∈L:=by
 induction L generalizing k with
 | nil=>simp [slot]
 | cons x l h=>cases k with
   | zero=>simp [slot]
   | succ k=>rcases h k with z|e
             · exact Or.inl z
             · exact Or.inr (List.mem_cons_of_mem _ e)
theorem slot_pos (L:List R)(p:∀x∈L,0≤x)(k:Nat):0≤slot L k:=by
 rcases selection L k with z|h
 · rw [z];grind
 · exact p _ h
private theorem mass_pos (L:List R)(p:∀x∈L,0≤x):0≤totalPower 1 L:=by
 induction L with
 | nil=>simp [totalPower]
 | cons x l ih=>have q:=ih (fun y e=>p y (by simp [e]));have v:=p x (by simp);simp only [totalPower,Semiring.pow_one];grind
private theorem below (a:R)(L:List R)(p:0≤a)(z:∀x∈L,x≤a)(k:Nat):slot L k≤a:=by
 rcases selection L k with e|h
 · rw [e];exact p
 · exact z _ h
theorem ranked (L:List R)(P:∀x∈L,0≤x)(D:falling L)(k:Nat):
 (((k+1:Nat):R)*slot L k) ≤ totalPower 1 L:=by
 induction L generalizing k with
 | nil=>simp only [slot,totalPower];grind
 | cons x l ih=>
   obtain ⟨u,v⟩:=D;have pp:=paux x l P
   have x0:=P x (by simp)
   cases k with
   | zero=>have m:=mass_pos l pp;simp [slot,totalPower,Semiring.pow_one];grind
   | succ k=>
     have E:=ih pp v k;have r:=below x l x0 u k
     simp only [slot,totalPower,Semiring.pow_one,Semiring.natCast_succ] at E ⊢;grind
where paux (x:R)(l:List R)(P:∀y∈x::l,0≤y):∀y∈l,0≤y:=fun y h=>P y (by simp [h])
private theorem ppos {x:R}(p:0≤x)(r:Nat):0≤x^r:=by
 induction r with
 | zero=>rw [Semiring.pow_zero];exact OrderedRing.zero_le_one
 | succ n h=>rw [Semiring.pow_succ];exact OrderedRing.mul_nonneg h p
private theorem pmono {x y:R}(p:0≤x)(v:x≤y)(n:Nat):x^n≤y^n:=by
 induction n with
 | zero=>rw [Semiring.pow_zero,Semiring.pow_zero];grind
 | succ n h=>
  have A:=OrderedRing.mul_le_mul_of_nonneg_right h p
  have B:=OrderedRing.mul_le_mul_of_nonneg_left v (ppos (show 0≤y by grind) n)
  rw [Semiring.pow_succ,Semiring.pow_succ];grind
private theorem tail_mass (L:List R)(a b:R)(a0:0≤a)(P:∀x∈L,0≤x)(bound:∀x∈L,a*x≤b)(n:Nat):
 a^n*totalPower (n+1) L≤b^n*totalPower 1 L:=by
 induction L with
 | nil=>simp only [totalPower];grind
 | cons x l ih=>
   have E:=ih (fun z e=>P z (by simp [e])) (fun z e=>bound z (by simp [e]))
   have px:=P x (by simp)
   have f:=OrderedRing.mul_le_mul_of_nonneg_right (pmono (OrderedRing.mul_nonneg a0 px) (bound x (by simp)) n) px
   rw [CommSemiring.mul_pow] at f
   simp only [totalPower,Semiring.pow_one];rw [Semiring.pow_succ x];grind
private theorem drop_below (L:List R)(P:∀x∈L,0≤x)(D:falling L)(k:Nat)(x:R)(h:x∈L.drop k):
 x≤slot L k:=by
 induction L generalizing k with
 | nil=>simp at h
 | cons a l ih=>
   cases k with
   | zero=>simp at h;rcases h with e|e
           · rw [e];grind [slot]
           · exact D.1 _ e
   | succ k=>exact ih (fun y b=>P y (by simp [b])) D.2 k h
private theorem split_trace (L:List R)(k n:Nat):
 totalPower n (L.take k)+totalPower n (L.drop k)=totalPower n L:=by
 induction L generalizing k with
 | nil=>simp only [List.take_nil,List.drop_nil,totalPower];grind
 | cons x l h=>cases k <;> simp only [List.take_zero,List.drop_zero,totalPower,List.take_succ_cons,List.drop_succ_cons] <;> grind
theorem tail_control (L:List R)(P:∀x∈L,0≤x)(D:falling L)(k n:Nat):
 let B:=totalPower 1 L;
 0≤totalPower (n+1) L-totalPower (n+1) (L.take k) ∧
 ((k+1:Nat):R)^n*(totalPower (n+1) L-totalPower (n+1) (L.take k))≤B^(n+1):=by
 intro B
 have dim:0≤((k+1:Nat):R):=by exact Nat.recOn (motive:=fun j=>0≤(j:R)) (k+1) (by simp only [Semiring.natCast_zero];grind) (fun j ih=>by rw [Semiring.natCast_succ];have u:0≤(1:R):=OrderedRing.zero_le_one;grind)
 have Q:∀x∈L.drop k,0≤x:=fun x h=>P x (List.mem_of_mem_drop h)
 have A:∀x∈L.drop k,((k+1:Nat):R)*x≤B:=by
   intro x hx;have v:=OrderedRing.mul_le_mul_of_nonneg_left (drop_below L P D k x hx) dim
   have z:=ranked L P D k;dsimp [B];grind
 have T:=tail_mass (L.drop k) _ B dim Q A n
 have e:=split_trace L k (n+1);have e1:=split_trace L k 1
 have hard:=mass_pos (L.take k) (fun x h=>P x (List.mem_of_mem_take h))
 have en:=ppos (mass_pos L P) n
 have mult:=OrderedRing.mul_le_mul_of_nonneg_left (show totalPower 1 (L.drop k)≤B by dsimp [B];grind) en
 have posN:∀xs:List R,(∀x∈xs,0≤x)→0≤totalPower (n+1) xs:=by
   intro xs;induction xs with
   | nil=>simp only [totalPower];grind
   | cons x l ih=>intro w;have a:=ih (fun y e=>w y (by simp [e]));have x0:=ppos (w x (by simp)) (n+1);simp only [totalPower];grind
 have q:=posN _ Q
 rw [Semiring.pow_succ B]
 have F:totalPower (n+1) L-totalPower (n+1) (L.take k)=totalPower (n+1) (L.drop k):=by grind
 rw [F];exact ⟨q,by dsimp [B] at T mult ⊢;grind⟩
#print axioms ranked
#print axioms tail_control
end LQG.Continuum.ClockSortedTrace
