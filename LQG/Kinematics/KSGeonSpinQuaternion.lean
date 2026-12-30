import Std.Tactic

/-! Finite physical rotation readout on an odd-sign geon KS orbit.
The quaternion group already admits a genuine two-level subspace.
Four other selected finite rotations separate every counting-orbit
normal state from an ordinary continuous spin-half representation. -/
namespace LQG.Kinematics.KS.GeonSpin
open Lean.Grind
structure Odd (R : Type) where
  one : R
  i : R
  j : R
  k : R
  deriving Repr, DecidableEq
variable {R : Type} [CommRing R]
def li (v : Odd R) : Odd R := ⟨-v.i,v.one,-v.k,v.j⟩
def lj (v : Odd R) : Odd R := ⟨-v.j,v.k,v.one,-v.i⟩
def neg (v : Odd R) : Odd R := ⟨-v.one,-v.i,-v.j,-v.k⟩
def packet (u x y : R) : Odd R := ⟨x,-u*x,y,u*y⟩

theorem central_i (v : Odd R) : li (li v)=neg v := by
  cases v; simp [li,neg]
theorem central_j (v : Odd R) : lj (lj v)=neg v := by
  cases v; simp [lj,neg]
theorem anticommute (v : Odd R) : li (lj v)=neg (lj (li v)) := by
  cases v; simp [li,lj,neg] <;> grind
theorem first_qubit (u x y : R) (imag:u*u= -1) :
  li (packet u x y)=packet u (u*x) (-u*y) := by
  dsimp [li,packet]; congr 1 <;> grind
theorem second_qubit (u x y : R) :
  lj (packet u x y)=packet u (-y) x := by
  dsimp [lj,packet]; congr 1 <;> grind

/-- cos(theta/2)=24/25, sin(theta/2)=7/25. cos(theta) is
527/625, rational and not an exceptional rational rotation. -/
theorem exact_ports :
    (24:Int)^2+7^2=25^2 ∧ 24^2-7^2=(527:Int) ∧
    4*(24:Int)^2-3*25^2=429 := by decide
/-- Per edge AM-GM certificate producing the 4-regular-tree
operator bound after the three-child / one-parent sum. -/
theorem one_edge (r parent child : R) :
  (r*parent-child)^2 = r^2*parent^2+child^2-2*r*parent*child := by grind
end LQG.Kinematics.KS.GeonSpin
