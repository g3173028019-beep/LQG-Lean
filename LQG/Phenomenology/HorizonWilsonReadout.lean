import Std
/-! Original SU(2)_k normalized Hopf visibility against the quantum
dimension squared ensemble: the true character ladder at every root,
all-label orthogonality AND diagonal mass. See horizon-wilson-readout.md. -/
namespace LQG.Phenomenology.HorizonWilsonReadout
open Std Lean.Grind
attribute [local instance] Semiring.natCast
variable {R:Type} [CommRing R]
def u (x:R):Nat→R
| 0=>0
| 1=>1
| j+2=>x*u x (j+1)-u x j
def mass (x y:R):Nat→R
| 0=>0
| j+1=>mass x y j+u x (j+1)*u y (j+1)
theorem energy (x:R)(n:Nat):
  (u x (n+1))^2+(u x n)^2-x*u x n*u x (n+1)=1:=by
  induction n with
  | zero=>simp [u] <;> grind
  | succ n ih=>
    change (x*u x (n+1)-u x n)^2+(u x (n+1))^2-
      x*u x (n+1)*(x*u x (n+1)-u x n)=1
    grind
theorem wronskian (x y:R)(n:Nat):
  (x-y)*mass x y n=u x (n+1)*u y n-u x n*u y (n+1):=by
  induction n with
  | zero=>simp [mass,u] <;> grind
  | succ n ih=>
    change (x-y)*(mass x y n+u x (n+1)*u y (n+1))=
      (x*u x (n+1)-u x n)*u y (n+1)-u x (n+1)*(y*u y (n+1)-u y n)
    grind
theorem diagonal_sum (x:R)(n:Nat):
  (4-x^2)*mass x x n=2*(n:R)+2*(u x n)^2-x*u x n*u x (n+1):=by
  induction n with
  | zero=>simp [u,mass] <;> grind
  | succ n ih=>
    rw [Semiring.natCast_succ]
    change (4-x^2)*(mass x x n+u x (n+1)*u x (n+1))=
      2*((n:R)+1)+2*(u x (n+1))^2-x*u x (n+1)*(x*u x (n+1)-u x n)
    have hn:=energy x n
    grind
theorem dirichlet_readout (n:Nat)(x y z:R)(xx:u x (n+1)=0)
    (yy:u y (n+1)=0)(distinct:z*(x-y)=1):
    mass x y n=0 ∧ (4-x^2)*mass x x n=2*((n:R)+1):=by
  have w:=wronskian x y n
  have d:=diagonal_sum x n
  have e:=energy x n
  rw [xx,yy] at w
  rw [xx] at d e
  have zw:=congrArg (fun v:R=>z*v) w
  grind
end LQG.Phenomenology.HorizonWilsonReadout
#print axioms LQG.Phenomenology.HorizonWilsonReadout.dirichlet_readout
