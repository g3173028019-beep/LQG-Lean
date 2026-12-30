import Std.Tactic

/-! Core algebra of the exterior electrostatic Legendre-to-Neumann
map on a Schwarzschild stretched sphere and the diagonal charge terms. -/
namespace LQG.Kinematics.KS.SchwarzschildPunctureEnergy
open Lean.Grind
variable {R : Type} [CommRing R]

def v (x q1 : R) := -(x-1)*q1
def v1 (x q1 q2 : R) := -q1-(x-1)*q2
def v2 (x q2 q3 : R) := -2*q2-(x-1)*q3

/-- Normal-derivative identity; the RHS vanishes on Legendre solutions. -/
theorem neumann_residue (x l q q1 q2 : R) :
    (x+1)*v1 x q1 q2 + v x q1 + l*q =
      -((x^2-1)*q2+2*x*q1-l*q) := by
  unfold v1 v
  grind

/-- (x-1)((x+1)v''+2v')-l v is the actual separated Maxwell
equation with l the positive angular Laplace eigenvalue. -/
theorem maxwell_from_legendre (x l q1 q2 q3 : R) :
    (x-1)*((x+1)*v2 x q2 q3+2*v1 x q1 q2)-l*v x q1 =
      -(x-1)*((x^2-1)*q3+4*x*q2+(2-l)*q1) := by
  unfold v2 v1 v
  grind

/-- Energy flux derivative minus the positive bulk integrand after
clearing the Schwarzschild lapse. -/
theorem green_identity (r f l u ur urr : R) :
    f*(2*r*u*ur+r^2*(ur^2+u*urr))-f*r^2*ur^2-l*u^2 =
      u*(f*(2*r*ur+r^2*urr)-l*u) := by grind

def charge : List R → R
  | [] => 0
  | x::xs => x + charge xs

def self : List R → R
  | [] => 0
  | x::xs => x^2 + self xs

def pairs : List R → R
  | [] => 0
  | x::xs => x * charge xs + pairs xs

/-- The surviving monopole includes every pair once with coefficient
two; the ultraviolet diagonal term instead uses only 'self'. -/
theorem monopole_separation (xs : List R) :
    (charge xs)^2 = self xs + 2*pairs xs := by
  induction xs with
  | nil => simp [charge, self, pairs] <;> grind
  | cons a xs ih =>
    simp only [charge, self, pairs]
    grind

end LQG.Kinematics.KS.SchwarzschildPunctureEnergy
