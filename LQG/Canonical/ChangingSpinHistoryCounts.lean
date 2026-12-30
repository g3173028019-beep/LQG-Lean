import Std

/-! Exact terminal-spin multiplicities for the j₁=1/2 graph-changing sector,
Zhang–Lewandowski–Ma 1805.08644. Graph histories (not merely spins) are
distinct basis kets. The upper and lower transitions have doubled spins
max(2,s)+1 and max(2,s)−1. We count kets, not transition probabilities.
No numerical cutoff or asymptotic equivalence is used. -/
namespace LQG.Canonical.ChangingSpinHistory
abbrev Word:=List Bool
def twice : Word→Nat
  | []=>1
  | true::w=>max 2 (twice w)+1
  | false::w=>max 2 (twice w)-1
def height (w:Word):Nat:=twice w-2
theorem hplus (w:Word):height (true::w)=height w+1:=by
  simp only [height,twice];omega
theorem hminus (w:Word):height (false::w)=height w-1:=by
  simp only [height,twice];omega
/-- Every ordered sequence of the two creation signs appears once. -/
def histories : Nat→List Word
  | 0=>[[]]
  | n+1=>(histories n).map (true::·) ++ (histories n).map (false::·)
theorem mem_histories (w:Word) (n:Nat) : w∈histories n ↔ w.length=n:=by
  induction n generalizing w with
  | zero=>simp [histories]
  | succ n ih=>
    cases w with
    | nil=>simp [histories,List.mem_map]
    | cons b w=>cases b <;>simp [histories,List.mem_map,ih]
theorem histories_nodup (n:Nat):(histories n).Nodup:=by
  induction n with
  | zero=>simp [histories]
  | succ n ih=>
    rw [histories,List.nodup_append]
    refine ⟨?_,?_,?_⟩
    · exact ih.map (true::·) (fun _ _ h e=>h (List.cons.inj e).2)
    · exact ih.map (false::·) (fun _ _ h e=>h (List.cons.inj e).2)
    · intro u hu v hv;obtain ⟨x,_,rfl⟩:=List.mem_map.mp hu
      obtain ⟨y,_,rfl⟩:=List.mem_map.mp hv;simp
def total (n:Nat) (f:Word→Nat):Nat:=((histories n).map f).sum
theorem total_succ (n:Nat) (f:Word→Nat):
    total (n+1) f=total n (fun w=>f (true::w))+total n (fun w=>f (false::w)):=by
  simp [total,histories,List.map_append,List.map_map,Function.comp_def]
theorem total_zero (n:Nat):total n (fun _=>0)=0:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [total_succ,ih]
theorem total_add (n:Nat) (f g:Word→Nat):
    total n (fun w=>f w+g w)=total n f+total n g:=by
  induction n generalizing f g with
  | zero=>simp [total,histories]
  | succ n ih=>
    rw [total_succ,total_succ n f,total_succ n g,
      ih (fun w=>f (true::w)) (fun w=>g (true::w)),
      ih (fun w=>f (false::w)) (fun w=>g (false::w))];omega

def indicator (j k:Nat):Nat:=if j=k then 1 else 0
theorem eq_indicator {a b c d:Nat}(h:(a=b)↔(c=d)):indicator a b=indicator c d:=by
  by_cases e:a=b
  · simp [indicator,e,h.mp e]
  · have k:c≠d:=fun v=>e (h.mpr v)
    simp [indicator,e,k]
def countH (n k:Nat):Nat:=total n (fun w=>indicator (height w) k)
theorem reflect_zero (n:Nat):countH (n+1) 0=countH n 0+countH n 1:=by
  unfold countH;rw [total_succ]
  have a:(fun w=>indicator (height (true::w)) 0)=(fun _=>0):=by
    funext w;simp [indicator,hplus]
  have b:(fun w=>indicator (height (false::w)) 0)=
      (fun w=>indicator (height w) 0+indicator (height w) 1):=by
    funext w;rw [hminus];unfold indicator;split <;> split <;> split <;> omega
  rw [a,b,total_zero,total_add];omega
theorem reflect_succ (n k:Nat):countH (n+1) (k+1)=countH n k+countH n (k+2):=by
  unfold countH;rw [total_succ];congr 1
  · congr 1;funext w;simp [indicator,hplus]
  · congr 1;funext w;rw [hminus];unfold indicator;split <;> split <;>omega

/-- Standard Pascal triangle, independent of the spin graph. -/
def binom : Nat→Nat→Nat
  | 0,0=>1
  | 0,_+1=>0
  | _+1,0=>1
  | n+1,k+1=>binom n k+binom n (k+1)
@[simp] theorem binom_zero (n:Nat):binom n 0=1:=by cases n <;>rfl
theorem binom_gt {n k:Nat} (h:n<k):binom n k=0:=by
  induction n generalizing k with
  | zero=>cases k <;>simp_all [binom]
  | succ n ih=>cases k with
    | zero=>omega
    | succ k=>rw [binom,ih (show n<k by omega),ih (show n<k+1 by omega)]
@[simp] theorem binom_diag (n:Nat):binom n n=1:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [binom,ih,binom_gt (show n<n+1 by omega)]
theorem binom_sym (a b:Nat):binom (a+b) a=binom (a+b) b:=by
  induction a generalizing b with
  | zero=>simp
  | succ a ih=>
    induction b with
    | zero=>simp
    | succ b ib=>
      have h1:=ih (b+1)
      have h2:=ib
      rw [show a+(b+1)=a+b+1 by omega] at h1
      rw [show a+1+b=a+b+1 by omega] at h2
      rw [show a+1+(b+1)=(a+b+1)+1 by omega]
      change binom (a+b+1) a+binom (a+b+1) (a+1)=binom (a+b+1) b+binom (a+b+1) (b+1)
      rw [h1,h2,Nat.add_comm]

def closed (n k:Nat):Nat:=if k≤n then binom n ((n-k)/2) else 0
theorem closed_succ (n k:Nat):closed (n+1) (k+1)=closed n k+closed n (k+2):=by
  by_cases big:k+2≤n
  · have h:n-k≥2:=by omega
    let t:=(n-(k+2))/2
    have e:(n-k)/2=t+1:=by dsimp [t];omega
    simp only [closed,ite_eq_left big,ite_eq_left (show k≤n by omega),
      ite_eq_left (show k+1≤n+1 by omega),show n+1-(k+1)=n-k by omega,e]
    change binom (n+1) (t+1)=binom n (t+1)+binom n t
    rw [binom,Nat.add_comm]
  · by_cases inside:k≤n
    · have e:(n-k)/2=0:=by omega
      simp [closed,big,inside,show k+1≤n+1 by omega,show n+1-(k+1)=n-k by omega,e]
    · simp [closed,inside,big,show ¬k+1≤n+1 by omega]
theorem closed_zero (n:Nat):closed (n+1) 0=closed n 0+closed n 1:=by
  cases n with
  | zero=>decide
  | succ s=>
    simp only [closed,Nat.zero_le,ite_eq_left,Nat.sub_zero,
      ite_eq_left (show 1≤s+1 by omega),show s+1-1=s by omega]
    let k:=s/2
    have hw:(s+1+1)/2=k+1:=by dsimp [k];omega
    rw [hw,binom]
    by_cases eq:(s+1)/2=k+1
    · rw [eq];change binom (s+1) k+binom (s+1) (k+1)=binom (s+1) (k+1)+binom (s+1) k
      omega
    · have e:(s+1)/2=k:=by dsimp [k] at *;omega
      have es:s+1=k+(k+1):=by dsimp [k] at *;omega
      have sym:binom (s+1) k=binom (s+1) (k+1):=by rw [es];exact binom_sym k (k+1)
      rw [e];change binom (s+1) k+binom (s+1) (k+1)=binom (s+1) k+binom (s+1) k
      rw [sym]
theorem count_height (n k:Nat):countH n k=closed n k:=by
  induction n generalizing k with
  | zero=>cases k <;>rfl
  | succ n ih=>
    cases k with
    | zero=>rw [reflect_zero,closed_zero,ih,ih]
    | succ k=>rw [reflect_succ,closed_succ,ih,ih]

def countSpin (n j:Nat):Nat:=total n (fun w=>indicator (twice w) j)
theorem lowest (n:Nat):countSpin (n+1) 1=binom n (n/2):=by
  unfold countSpin;rw [total_succ]
  have a:(fun w=>indicator (twice (true::w)) 1)=(fun _=>0):=by
    funext w;change (if max 2 (twice w)+1=1 then (1:Nat) else 0)=0
    exact ite_eq_right (show max 2 (twice w)+1≠1 by omega)
  have b:(fun w=>indicator (twice (false::w)) 1)=(fun w=>indicator (height w) 0):=by
    funext w;apply eq_indicator;simp only [height,twice];omega
  rw [a,b,total_zero,Nat.zero_add];change countH n 0=_
  rw [count_height];simp [closed]
theorem next_lowest (n:Nat):countSpin (n+1) 2=closed n 1:=by
  unfold countSpin;rw [total_succ]
  have a:(fun w=>indicator (twice (true::w)) 2)=(fun _=>0):=by
    funext w;change (if max 2 (twice w)+1=2 then (1:Nat) else 0)=0
    exact ite_eq_right (show max 2 (twice w)+1≠2 by omega)
  have b:(fun w=>indicator (twice (false::w)) 2)=(fun w=>indicator (height w) 1):=by
    funext w;apply eq_indicator;simp only [height,twice];omega
  rw [a,b,total_zero,Nat.zero_add];exact count_height n 1
theorem above (n k:Nat):countSpin (n+1) (k+3)=closed n k+closed n (k+2):=by
  unfold countSpin;rw [total_succ]
  have a:(fun w=>indicator (twice (true::w)) (k+3))=(fun w=>indicator (height w) k):=by
    funext w;apply eq_indicator;simp only [height,twice];omega
  have b:(fun w=>indicator (twice (false::w)) (k+3))=(fun w=>indicator (height w) (k+2)):=by
    funext w;apply eq_indicator;simp only [height,twice];omega
  rw [a,b];change countH n k+countH n (k+2)=_;rw [count_height,count_height]
#print axioms histories_nodup
#print axioms count_height
#print axioms lowest
#print axioms above
end LQG.Canonical.ChangingSpinHistory
