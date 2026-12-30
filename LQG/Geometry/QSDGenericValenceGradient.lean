/- Valence-independent oriented germ gradient coefficients.
The exact radical contraction is purely a scalar incidence identity,
valid for every magnetic matrix element. Euler counts each homogeneous
triple three times. Uniform operator estimates are in the analytic note. -/
namespace LQG.Geometry.QSDGenericValenceGradient
open Lean.Grind
variable {R:Type} [CommRing R]
def sumN (f:Nat→R) : Nat→R
 | 0=>0
 | n+1=>sumN f n+f n
theorem add_sum (a b:Nat→R) (n:Nat):
 sumN (fun i=>a i+b i) n = sumN a n+sumN b n := by
 induction n with
 | zero => simp [sumN] <;> grind
 | succ n ih => simp only [sumN];rw [ih]; grind
theorem left_sum (t:R) (a:Nat→R) (n:Nat):
 t*sumN a n=sumN (fun i=>t*a i) n := by
 induction n with
 | zero => simp [sumN] <;> grind
 | succ n ih => simp only [sumN];grind
theorem right_sum (t:R) (a:Nat→R) (n:Nat):
 sumN a n*t=sumN (fun i=>a i*t) n := by
 induction n with
 | zero => simp [sumN] <;> grind
 | succ n ih => simp only [sumN];grind
theorem zero_sum (n:Nat): sumN (fun _=>(0:R)) n=0 := by
 induction n with
 | zero => rfl
 | succ n ih => simp [sumN,ih] <;> grind
theorem sum_congr (n:Nat) (a b:Nat→R) (h:∀i<n,a i=b i):
 sumN a n=sumN b n := by
 induction n with
 | zero => rfl
 | succ n ih =>
   simp only [sumN]
   rw [ih (fun i hi=>h i (by omega)), h n (by omega)]
theorem sum_swap (f:Nat→Nat→R) (n m:Nat):
 sumN (fun i=>sumN (f i) m) n =
 sumN (fun j=>sumN (fun i=>f i j) n) m := by
 induction n with
 | zero => simp [sumN,zero_sum]
 | succ n ih =>
   simp only [sumN]
   rw [ih,add_sum]
theorem radical_gradient (d w:Nat) (a:Nat→Nat→R)
 (κ p:Nat→R) (h:∀i<w,sumN (fun k=>a i k*κ k) d=0) :
 sumN (fun k=>κ k*sumN (fun i=>a i k*p i) w) d=0 := by
 have hh :
   sumN (fun k=>κ k*sumN (fun i=>a i k*p i) w) d =
    sumN (fun k=>sumN (fun i=>a i k*κ k*p i) w) d := by
   apply sum_congr
   intro k hk
   rw [left_sum]
   apply sum_congr
   intro i hi
   grind
 rw [hh,sum_swap]
 have he:sumN (fun j=>sumN (fun i=>a j i*κ i*p j) d) w=
   sumN (fun j=>(0:R)) w := by
   apply sum_congr
   intro j hj
   rw [←right_sum,h j hj]
   grind
 rw [he,zero_sum]
theorem cubic_euler (e x y z:R) :
 x*(e*y*z)+y*(e*x*z)+z*(e*x*y)=3*(e*x*y*z) := by grind
#print axioms sum_swap
#print axioms radical_gradient
#print axioms cubic_euler
end LQG.Geometry.QSDGenericValenceGradient
