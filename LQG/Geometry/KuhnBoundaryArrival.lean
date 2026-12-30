import Std
namespace LQG.Geometry.KuhnBoundaryArrival
section Walk
variable {R : Type} [Zero R] [One R] [Add R] [Mul R]
def walk (a b c : Nat → R) : Nat → Nat → R
 | 0, 0 => 1
 | 0, _+1 => 0
 | p+1, 0 => b 0 * walk a b c p 0 + c 0 * walk a b c p 1
 | p+1, j+1 => a j * walk a b c p j + b (j+1) * walk a b c p (j+1) + c (j+1) * walk a b c p (j+2)
def front (a : Nat → R) : Nat → R
 | 0 => 1
 | n+1 => a n * front a n
theorem outruns (mz : ∀ x : R, x*0=0) (az : ∀ x : R, x+0=x) (a b c : Nat → R) : ∀ p j, p<j → walk a b c p j=0 := by
 intro p
 induction p with
 | zero => intro j h; cases j with | zero => omega | succ j => rfl
 | succ p ih =>
   intro j h
   cases j with
   | zero => omega
   | succ j =>
     rw [walk, ih j (by omega), ih (j+1) (by omega), ih (j+2) (by omega)]
     simp only [mz,az]
theorem first (mz : ∀ x : R, x*0=0) (az : ∀ x : R, x+0=x) (a b c : Nat → R) : ∀ p, walk a b c p p=front a p := by
 intro p
 induction p with
 | zero => rfl
 | succ p ih =>
   rw [walk,front,ih,outruns mz az a b c p (p+1) (by omega),outruns mz az a b c p (p+2) (by omega)]
   simp only [mz,az]
end Walk
section Sign
open Lean.Grind
variable {R : Type} [CommRing R]
def characteristic (x : R) : List R → R
 | [] => 1
 | h::l => (x-h)*characteristic x l
def evenOdd (t : R) : List R → R×R
 | [] => (1,0)
 | h::l => (t*(evenOdd t l).2-h*(evenOdd t l).1, (evenOdd t l).1-h*(evenOdd t l).2)
theorem expand (x : R) (l : List R) : characteristic x l=(evenOdd (x*x) l).1+x*(evenOdd (x*x) l).2 := by
 induction l with
 | nil => dsimp only [characteristic,evenOdd];grind
 | cons h l ih => dsimp only [characteristic,evenOdd];rw [ih];grind
theorem root (x : R) (l : List R) (hx : x∈l) : characteristic x l=0 := by
 induction l with
 | nil => simp at hx
 | cons h l ih =>
   rcases List.mem_cons.mp hx with eq|old
   · subst h;dsimp only [characteristic];grind
   · dsimp only [characteristic];rw [ih old];grind
theorem signedInverse (x : R) (l : List R) (hx : x∈l) : x*(evenOdd (x*x) l).2 = -(evenOdd (x*x) l).1 ∧ characteristic (-x) l=(evenOdd (x*x) l).1+(evenOdd (x*x) l).1 := by
 have hp:=expand x l
 have hm:=expand (-x) l
 have hs : (-x)*(-x)=x*x := by grind
 rw [hs] at hm
 rw [root x l hx] at hp
 constructor <;> grind
#print axioms first
#print axioms signedInverse
end Sign
end LQG.Geometry.KuhnBoundaryArrival
