import Std.Tactic

/-! All coarse Nyquist cells of the common-vertex Weyl propagator.
The finite spectral count precedes the optional Bloch winding
interpretation, which requires continuous quasimomentum. -/
namespace LQG.Kinematics.FoldedWeylNodes
open Lean.Grind

def land (evenGraph : Bool) (fineNode : Nat) : Nat :=
  if evenGraph then 0 else fineNode

def sum8 (f : Nat → Int) : Int :=
  f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7

/-- Refined momentum differs by pi/a_m times a binary vector. Its
image on sites spaced by a is m times this vector modulo two. -/
theorem parity_landing (m b : Nat) :
    ((2*m)*b)%2=0 ∧ ((2*m+1)*b)%2=b%2 := by
  constructor
  · have h : 2*m*b=(m*b)*2 := by grind
    rw [h]
    omega
  · have h : (2*m+1)*b=(m*b)*2+b := by grind
    rw [h]
    omega

def count (e : Bool) (coarse : Nat) : Int :=
  sum8 (fun b => if land e b=coarse then 1 else 0)

def signedCount (e : Bool) (coarse : Nat) : Int :=
  sum8 (fun b => if land e b=coarse then
    (if b%2=0 then 1 else -1) else 0)

theorem all_coarse_trace : ∀ c : Fin 8,
    count false c=1 ∧ count true c=(if c.val=0 then 8 else 0) := by decide
theorem all_coarse_axis : ∀ c : Fin 8,
    signedCount false c=(if c.val%2=0 then 1 else -1) ∧
    signedCount true c=0 := by decide

variable {R : Type} [CommRing R]

/-- Uniform trace budget and the obstruction: each noncentral mode
keeps exactly the acoustic helicity difference. -/
theorem physical_budget (o e : R) :
    (o+8*e)+7*o=8*(o+e) ∧ (o+4*e)-4*e=o := by grind

/-- Determinant of the actual imaginary-frequency Pauli numerator.
The matrix is t*I+i*(x sigma_x + y sigma_y + z sigma_z). -/
theorem quaternion_det (i t x y z : R) (hi : i^2= -1) :
    (t+i*z)*(t-i*z)-(i*x+y)*(i*x-y)=t^2+x^2+y^2+z^2 := by grind

def sig (b : Nat) : Int := if b%2=0 then 1 else -1
def orient (c : Nat) : Int := sig c*sig (c/2)*sig (c/4)
theorem relative_charges :
    (orient 0,orient 1,orient 2,orient 3,orient 4,orient 5,orient 6,orient 7)
       = (1,-1,-1,1,-1,1,1,-1) := by rfl
theorem zero_total_charge : sum8 orient=0 := by decide

/-- Invertibility of the leading matrix on a sphere reduces to a
positive sum of four squares; the weights multiplying frequency and
space differ in the central cell, but not their signs. -/
theorem central_coefficients (o e t x y z : R) :
    ((o+8*e)*t)^2+(o*x)^2+(o*y)^2+(o*z)^2 =
      (o+8*e)^2*t^2+o^2*(x^2+y^2+z^2) := by grind
end LQG.Kinematics.FoldedWeylNodes
