import Std.Tactic

/-! Closed Einstein--Yang--Mills, synchronized flat real Barbero
connections, and the unique true spin-isospin spectral crossing. -/
namespace LQG.Kinematics.KS.YangMillsBarberoSlab
open Lean.Grind
variable {R : Type} [CommRing R]

def ncs (f : R) := 3*f^2-2*f^3
theorem two_vacua (f : R) : ncs (1-f)=1-ncs f := by
  simp only [ncs]
  grind
theorem potential_gap (f : R) :
    1-16*f^2*(1-f)^2=(2*f-1)^2*(1+4*f*(1-f)) := by grind

/-- Real gravitational Barbero amplitude f_A=(1+γ a'/a)/2.
Its flat slices need not be trivial spacetime-curvature slices. -/
theorem barbero_flat (x a : R) (ha : 2*a=1+x) :
    4*a*(a-1)=x^2-1 := by grind

/-- In the spin ⊗ fundamental color computational basis
Σ σ_i τ_i = 2 SWAP - I. Its spectral-norm equality subspace
is exactly the singlet: apply the identity to real/imaginary parts. -/
theorem singlet_defect (a b c d : R) :
    9*(a^2+b^2+c^2+d^2)-
        (a^2+(2*c-b)^2+(2*b-c)^2+d^2)
       =8*a^2+4*(b+c)^2+8*d^2 := by grind

theorem singlet_branch (b f : R) :
    -3*b-2*f*(2*(-b)-b)=3*(2*f-1)*b ∧
    -3*(-b)-2*f*(2*b-(-b))=3*(2*f-1)*(-b) := by
  constructor <;> grind

/-- Nonzero homogeneous electric field at f=0 or f=1 is allowed.
Curvature-free here always refers to the spatial connection. -/
theorem conserved_energy_deriv (f v acc : R)
    (h : acc= -4*f*(1-f)*(1-2*f)) :
    2*v*acc+8*f*(1-f)*(1-2*f)*v=0 := by grind

end LQG.Kinematics.KS.YangMillsBarberoSlab
