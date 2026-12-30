import Std
namespace LQG.Canonical.QuantumFusionLoopObstruction
open Lean.Grind Std
variable {R:Type} [Field R]
def step (x:R)(p:R×R):R×R := (p.2,x*p.2-p.1)
def row (x:R):Nat→R×R
 | 0 => (0,1)
 | n+1 => step x (row x n)
def addRow (x:R)(p q:R×R):R×R := (p.1*q.2+p.2*q.1-x*p.1*q.1,p.2*q.2-p.1*q.1)
theorem addStep (x:R)(p q:R×R):addRow x p (step x q)=step x (addRow x p q) := by
 apply Prod.ext <;> dsimp [step,addRow] <;> grind
theorem powers (x:R)(m n:Nat):addRow x (row x m) (row x n)=row x (m+n) := by
 induction n with
 | zero => apply Prod.ext <;> simp [row,addRow] <;> grind
 | succ n ih => rw [row,addStep,ih]; rfl
theorem double (x:R)(n:Nat):(row x (n+n)).2=(row x n).2^2-(row x n).1^2 := by
 rw [←powers x n n]; dsimp [addRow]; grind
#print axioms powers
#print axioms double
end LQG.Canonical.QuantumFusionLoopObstruction
