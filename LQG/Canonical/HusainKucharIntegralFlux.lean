import Std
namespace LQG.Canonical.HusainKucharIntegralFlux
open Lean.Grind Std
abbrev I := Fin 3
def sg (a b:I):Int := if a=b then 0 else if a<b then 1 else -1
def ep (a b c:I):Int:=sg a b*sg a c*sg b c
def yi (a:I):Nat:=if a=1 then 1 else 0
theorem oneImaginary : ∀ a b c:I, ep a b c≠0 → yi a+yi b+yi c=1 := by decide +kernel
def amp (axis step:I)(n k:Int):Int :=
 if axis=2 then (if step=1 then n-2*k else 0)
 else if step=0 then (if axis=1 then -k else k)
 else if step=2 then n-k else 0
theorem physicalRow (n k:Int): amp 0 0 n k=k ∧ amp 0 2 n k=n-k ∧ amp 1 0 n k= -k ∧ amp 1 2 n k=n-k ∧ amp 2 1 n k=n-2*k := by simp [amp]
theorem endpoints (n:Int):amp 0 0 n 0=0 ∧ amp 1 0 n 0=0 ∧ amp 0 2 n n=0 ∧ amp 1 2 n n=0 := by simp [amp]
theorem sl2 (n k:Int):(n-k)*(k+1)-k*(n-k+1)=n-2*k := by grind
#print axioms oneImaginary
#print axioms sl2
end LQG.Canonical.HusainKucharIntegralFlux
