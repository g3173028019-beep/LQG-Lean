import Std
namespace LQG.Geometry.LargeFaceBetaSpectrum
open Lean.Grind
abbrev Poly:=Nat→Int
def base:Poly | 0=>1 | _+1=>0
def shift (p:Poly):Poly | 0=>0 | n+1=>p n
def lin (a:Int) (p:Poly) (n:Nat):Int:=p n+a*shift p n
def power (a:Int):Nat→Poly→Poly | 0,p=>p | n+1,p=>lin a (power a n p)
def choose:Nat→Nat→Nat
 | 0,0=>1 | 0,_+1=>0 | _+1,0=>1 | n+1,k+1=>choose n k+choose n (k+1)

/-- Coherent angular mean of |2x-1|^(1/2) at occupations r,t.
Only even powers of u=2x-1 survive. Works at arbitrary finite excitation. -/
def entry (r t:Nat):Rat:=
 let s:=r+t
 let p:=power 1 r (power (-1) t base)
 (s+1:Rat)*(choose s r:Rat)/(2:Rat)^s *
   ((List.range (s/2+1)).map fun k=>(p (2*k):Rat)*2/((4*k+3:Nat):Rat)).sum

theorem order_lins (a b:Int) (p:Poly):lin a (lin b p)=lin b (lin a p) := by
 funext n; cases n with
 | zero => simp [lin,shift]
 | succ n => cases n <;> simp [lin,shift] <;> grind

theorem lin_power (a b:Int) (n:Nat) (p:Poly):
 lin a (power b n p)=power b n (lin a p) := by
 induction n with
 | zero=>rfl
 | succ n ih=>
   change lin a (lin b (power b n p)) = lin b (power b n (lin a p))
   rw [order_lins a b,ih]

theorem entries : entry 1 0=2/3 ∧ entry 2 0=5/7 ∧ entry 1 1=4/7 ∧
 entry 3 0=16/21 ∧ entry 2 1=4/7 ∧ entry 2 2=40/77 ∧ entry 4 0=185/231 := by
 decide +kernel

#print axioms lin_power
#print axioms entries
end LQG.Geometry.LargeFaceBetaSpectrum
