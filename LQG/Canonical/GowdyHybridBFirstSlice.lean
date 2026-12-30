import Std
namespace LQG.Canonical.HybridBFirst
open Lean.Grind Std
variable {R:Type} [Field R]
def bSq (x y d:R):R := 2*x*y*d^2
theorem couplingScale (x y z d e r:R) :
 bSq (z*x) y d*bSq (z*x) y e*r=z^2*(bSq x y d*bSq x y e*r) := by unfold bSq; grind
theorem faces (l:R) : 2*(l^4-(l-1)*l^3)=2*l^3 ∧
 2*(l^4-(l-1)^2*l^2)=4*l^3-2*l^2 := by constructor <;> grind
theorem weights : ((2:Nat)*4*2)^2*6*2=3072 ∧
 (2:Nat)*(4-2)*4*2=32 ∧ 3*(32:Nat)^2=3072 := by decide +kernel
def dot (f g : Nat→R) : Nat→R | 0=>0 | n+1=>dot f g n+f n*g n
theorem dotZero (f g:Nat→R) : ∀(n:Nat), (∀k,k<n→f k*g k=0)→dot f g n=0
 | 0,_ => rfl
 | n+1,h => by rw [dot,dotZero f g n (fun k hk=>h k (by omega)),h n (by omega)]; grind
#print axioms couplingScale
#print axioms faces
#print axioms weights
#print axioms dotZero
end LQG.Canonical.HybridBFirst
