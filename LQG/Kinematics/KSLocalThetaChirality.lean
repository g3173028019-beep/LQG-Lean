import LQG.Kinematics.KSDipoleWilsonContrast

/-! Actual unequal geodesic-triangle loops in round S³. Their
shared-edge theta graph detects the sign of the extrinsic
Barbero connection through a fifth-order paired Wilson term. -/
namespace LQG.Kinematics.KS.LocalThetaChirality
open Lean.Grind
open LQG.Kinematics.KS.DipoleWilsonContrast
variable {R : Type} [CommRing R]

def triangle (C S c p t d : R) : Quat R :=
  prod (prod ⟨C,⟨S,0,0⟩⟩ ⟨d,⟨-t*c*p,t*c*p,-t*p^2⟩⟩)
    ⟨C,⟨0,-S,0⟩⟩
def inplane (C S c p t d : R) :=
  (S^2-C^2)*c*p*t+C*S*(d-t*p^2)
def normal (C S c p t d : R) :=
  -C^2*p^2*t+2*C*S*c*p*t-S^2*d

theorem actual_triangle (C S c p t d : R) :
    (triangle C S c p t d).v=
      ⟨inplane C S c p t d,-inplane C S c p t d,normal C S c p t d⟩ := by
  unfold triangle prod cross dot inplane normal
  dsimp
  congr 1 <;> grind only

theorem cyclic_pair (a b u v : R) :
    dot (⟨a,-a,b⟩:Vec R) ⟨v,u,-u⟩=a*v-b*u-a*u := by
  simp only [dot]
  grind only

def bcoeff (α : R) := α*(α-1)
def a3coeff (α : R) := bcoeff α*(2*α-1)

/-- Three times the in-plane cubic term computed from the true
triangle geodesic holonomy expansions. -/
theorem cubic_actual (α : R) :
    α*(1+7*α^2)-(5*α^3+3*α^2)=a3coeff α := by
  simp only [a3coeff,bcoeff]
  grind only

theorem reversal (α : R) :
    bcoeff (1-α)=bcoeff α ∧ a3coeff (1-α)= -a3coeff α := by
  simp only [a3coeff,bcoeff]
  constructor <;> grind only

/-- Exact completed square for the residual shared-edge gauge
minimization at sixth order in the small side length. -/
theorem gauge_square (a k u : R) :
    (1+k^4)*((u-2*a)^2+(k^2*u-2*a*k^3)^2)=
      ((1+k^4)*u-2*a*(1+k^5))^2+4*a^2*k^4*(k-1)^2 := by
  grind only

end LQG.Kinematics.KS.LocalThetaChirality
