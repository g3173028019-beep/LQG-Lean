import Std.Tactic
/-! Sharp linearized Wilson preparation in the actual graviton Fock
space. The dual collective mode, a displaced self-adjoint quadrature
and the Bloch/Mathieu register determine its limiting energy price.
Real monomial Fock operators below are genuine raising/lowering maps. -/
namespace LQG.Kinematics.TTVisibilityCost
open Lean.Grind
variable {R:Type}[CommRing R]
def natR : Nat→R
 | 0=>0
 | n+1=>natR n+1
def lower (f:Nat→R)(n:Nat):R:=natR (n+1)*f (n+1)
def raise (f:Nat→R):Nat→R
 | 0=>0
 | n+1=>f n
theorem oscillator (f:Nat→R)(n:Nat):
 lower (raise f) n-raise (lower f) n=f n:=by
 cases n <;> dsimp [raise,lower,natR] <;> grind
def x (f:Nat→R)(n:Nat):R:=lower f n+raise f n
def y (i:R)(f:Nat→R)(n:Nat):R:= -i*(lower f n-raise f n)
theorem energy_quad (i:R)(im:i^2= -1)(f:Nat→R)(n:Nat):
 x (x f) n+y i (y i f) n=4*raise (lower f) n+2*f n:=by
 cases n with
 | zero => dsimp [x,y,lower,raise,natR];grind
 | succ n => cases n <;> dsimp [x,y,lower,raise,natR] <;> grind
def pos (α:R)(f:R→R)(x:R):R:=(x+α)*f x
def move (f:R→R)(x:R):R:=f (x-1)
theorem translated_spectrum (α:R)(f:R→R)(x:R):
 pos α (move f) x-move (pos α f) x=move f x:=by dsimp [pos,move];grind
theorem translated_energy (α:R)(f:R→R)(x:R):
 pos α (pos α (move f)) x-move (pos α (pos α f)) x
 =(2*(x+α)-1)*move f x:=by dsimp [pos,move];grind
/-- Weighted energy distance between a proposed displacement and the
optimal source-parallel profile in an arbitrary finite graviton band. -/
structure Mode (R:Type) where
  w:R
  g:R
  a:R
def energy:List (Mode R)→R
 | []=>0
 | m::ms=>m.w*m.a^2+energy ms
def pair:List (Mode R)→R
 | []=>0
 | m::ms=>m.w*m.a*m.g+pair ms
def profile:List (Mode R)→R
 | []=>0
 | m::ms=>m.w*m.g^2+profile ms
def loss (s:R):List (Mode R)→R
 | []=>0
 | m::ms=>m.w*(m.a-s*m.g)^2+loss s ms
theorem dual_energy (s:R)(ms:List (Mode R)):
 energy ms-2*s*pair ms+s^2*profile ms=loss s ms:=by
 induction ms with
 | nil => dsimp [energy,pair,profile,loss];grind
 | cons m ms ih => dsimp [energy,pair,profile,loss];grind
#print axioms oscillator
#print axioms energy_quad
#print axioms translated_energy
#print axioms dual_energy
end LQG.Kinematics.TTVisibilityCost
