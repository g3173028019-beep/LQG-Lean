import Std
namespace LQG.Canonical.HusainKucharHomologyArea
open Lean.Grind Std
def positive : List Bool → Nat
 | [] => 0
 | b::t => (if b then 1 else 0)+positive t
def negative : List Bool → Nat
 | [] => 0
 | b::t => (if b then 0 else 1)+negative t
theorem ledger (w:List Bool):positive w+negative w=w.length := by
 induction w with
 | nil => rfl
 | cons b t ih => cases b <;> simp [positive,negative] <;> omega
theorem primitive (w:List Bool)(h:positive w=negative w+1):w.length=2*negative w+1 := by have := ledger w; omega
theorem sharp : positive [true]=1 ∧ negative [true]=0 := by decide
theorem radicand (k:Nat):(k+1)*(k+3)=3+k*(k+4) := by grind
#print axioms primitive
#print axioms radicand
end LQG.Canonical.HusainKucharHomologyArea
