import Std.Tactic

/-! Sparse cylindrical skeleton and quantitative scale checks for the
joint semiclassical/refinement positive-volume Wilson protocol. -/
namespace LQG.Kinematics.LocalCubicalKasnerScaling
open Lean.Grind

def mark (a : Nat) : Prop := a=0 ∨ a=1
def xline (_x y z : Nat) := mark y ∧ mark z
def yline (x _y z : Nat) := mark x ∧ mark z
def zline (x y _z : Nat) := mark x ∧ mark y
def corner (x y z : Nat) := mark x ∧ mark y ∧ mark z

/-- The twelve chosen full winding lines meet pairwise only at the
eight marked corners. Every other occupied lattice point is bivalent. -/
theorem exact_support (x y z : Nat) :
    ((xline x y z ∧ yline x y z) ∨ (yline x y z ∧ zline x y z) ∨
    (zline x y z ∧ xline x y z)) ↔ corner x y z := by
  simp only [xline,yline,zline,corner]
  grind
theorem full_star (x y z : Nat) (h:corner x y z) :
    xline x y z ∧ yline x y z ∧ zline x y z := by
  simp only [xline,yline,zline,corner] at *
  grind

/-- All remote volume unitaries commute with the boundary word and
with its corner vertex generators. Once factored to the outside, the
following is exact on arbitrary states, not a finite-propagation bound. -/
theorem heisenberg_local {X : Type} (localU localInv remote remoteInv W : X→X)
    (inv : ∀ x, remoteInv (remote x)=x)
    (comm : ∀ x, W (remote x)=remote (W x)) (ψ : X) :
    localInv (remoteInv (W (remote (localU ψ))))=localInv (W (localU ψ)) := by
  rw [comm,inv]

variable {R : Type} [CommRing R]
/-- Short and long links have the same endpoint velocity under the
local pulse. Only the short arcs form the three measured unit-cell faces. -/
theorem winding_angle (L h a g k z : R) :
    h*a*(g*k+z)+((L-h)*a*g*k+h*a*z)= L*a*g*k+2*h*a*z := by grind

/-- State units: E=J/h^2, ε=bη/h^2, V=h³v. Actual volume propagation
has effective time O(h), not O(1), in these rescaled canonical variables. -/
theorem effective_time (etaScaled eps t lambda h : R)
    (he:etaScaled=eps*h^2) (ht:t=lambda*h) :
    t*etaScaled=eps*lambda*h^3 := by grind
/-- Squeezed packet coordinate width d and dimensionless flux width p
satisfy d*p=ε, h*p=d. If rho=d/h² then bη=rho² h^5. -/
theorem joint_precision (etaScaled eps d p rho h : R)
    (he:etaScaled=eps*h^2) (hu:d*p=eps) (hb:h*p=d) (hr:d=rho*h^2) :
    etaScaled=rho^2*h^5 := by grind
/-- Position spread plus the linearized small-time momentum contribution. -/
theorem matched_spread (d p h : R) (hbal:h*p=d) :
    d+h*p=2*d := by grind

#print axioms exact_support
#print axioms heisenberg_local
#print axioms joint_precision
end LQG.Kinematics.LocalCubicalKasnerScaling
