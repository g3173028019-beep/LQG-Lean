import Std
namespace LQG.Phenomenology.HorizonTwoBath
open Lean.Grind Std
def total (f:Nat→Nat):Nat→Nat | 0=>0 | n+1=>total f n+f n
private theorem total_congr (f g:Nat→Nat)(n:Nat)(h:∀i,i<n→f i=g i):
    total f n=total g n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [total,total,ih (fun i hi=>h i (by omega)),h n (by omega)]
private theorem total_add (f g:Nat→Nat)(n:Nat):
    total (fun i=>f i+g i) n=total f n+total g n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [total,ih];omega
theorem magnetic_window (h k offset down up:Nat)(h1:k≤h)(h2:offset≤k):
    (down≤h ∧ up≤k ∧ up=down+offset) ↔ (down≤k-offset ∧ up=down+offset):=by omega
def increment (f:Nat→Nat):Nat→Nat | 0=>f 0 | n+1=>f (n+1)-f n
theorem recover_fusion_weights (f:Nat→Nat)(mono:∀i,f i≤f (i+1))(j:Nat):
    total (increment f) (j+1)=f j:=by
  induction j with
  | zero=>simp [total,increment]
  | succ j ih=>
    change total (increment f) (j+1)+(f (j+1)-f j)=f (j+1)
    rw [ih];have h:=mono j;omega
theorem mixture_mass (w:Nat→Nat)(n:Nat):
    total (fun j=>total w (j+1)) n=total (fun l=>(n-l)*w l) n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change total (fun j=>total w (j+1)) n+total w (n+1)=
      total (fun l=>(n+1-l)*w l) n+(n+1-n)*w n
    have eq:total (fun l=>(n+1-l)*w l) n=
      total (fun l=>(n-l)*w l+w l) n:=by
      apply total_congr;intro i hi
      rw [show n+1-i=(n-i)+1 by omega,Nat.add_mul,Nat.one_mul]
    rw [eq,total_add,ih,show n+1-n=1 by omega,Nat.one_mul,total];omega
def channel (h k j:Nat):Nat:=h-k+2*j
def allowed (c d J:Nat):Prop:=c-d≤J ∧ J≤c+d ∧ J%2=(c+d)%2
theorem plateau (h k c d j:Nat)(hk:k≤h)(cd:d≤c)(rank:j≤k)
    (cap:h+k≤c+d)(par:(h+k)%2=(c+d)%2):
    allowed c d (channel h k j) ↔ max (h-k) (c-d)≤channel h k j:=by
  unfold allowed channel;omega
theorem witness (h low k c:Nat)(hk:k≤h)(kpos:0<k)(hl:low≤h)
    (possible:low≤c+k)(gap:c<h+k)(par:h%2=(c+k)%2):
    let j:=min h (c+k)
    low≤j ∧ j≤h ∧ j%2=h%2 ∧ k≤j ∧ j-k≤c ∧ c<j+k ∧ (j+k)%2=c%2:=by
  dsimp
  by_cases e:h≤c+k
  · rw [Nat.min_eq_left e];omega
  · rw [Nat.min_eq_right (by omega)];omega
def choose:Nat→Nat→Nat | _,0=>1 | 0,_+1=>0 | n+1,k+1=>choose n k+choose n (k+1)
private theorem choose_pos (n k:Nat)(hk:k≤n):0<choose n k:=by
  induction n generalizing k with
  | zero=>
    have e:k=0:=by omega
    subst k
    decide
  | succ n ih=>cases k with
    | zero=>change 0<1;decide
    | succ k=>rw [choose];have e:=ih k (by omega);omega
theorem symmetric_channel_present (r:Nat):0<choose (2*r) r:=choose_pos _ _ (by omega)
theorem true_area_fraction (n:Rat)(hn:1<n):n*(n+2)<3*n^2:=by
  have h:=OrderedRing.mul_pos (show 0<n by grind) (show 0<n-1 by grind);grind
end LQG.Phenomenology.HorizonTwoBath
#print axioms LQG.Phenomenology.HorizonTwoBath.mixture_mass
#print axioms LQG.Phenomenology.HorizonTwoBath.plateau
#print axioms LQG.Phenomenology.HorizonTwoBath.witness
