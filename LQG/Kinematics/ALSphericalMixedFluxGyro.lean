import LQG.Kinematics.ALTTKasnerStapleWilson

/-! A purely gravitational mixed flux/parallel-transport readout using
three independent SU(2) petals. Verify true spinor matrix-element
kernels, the finite symmetric-power contraction and the residual Gauss
orbit Hessian; the growing-spin estimates are analytical. -/
namespace LQG.Kinematics.SphericalMixedFluxGyro
open Lean.Grind
open LQG.Kinematics.KasnerStapleWilson
variable {R : Type} [CommRing R]

/-- In quaternion coordinates U=sI−i v·σ this is I+n·σ, twice
an actual unit spinor projector if n is a real unit vector. -/
def twiceProj (i : R) (n : V R) : Q R := ⟨1,scale i n⟩
def pauli (i : R) (u : V R) : Q R := ⟨0,scale i u⟩

theorem projector_overlap (i : R) (hi:i^2= -1) (n m : V R) :
    (mul (twiceProj i n) (twiceProj i m)).s=1+dot n m := by
  dsimp [twiceProj,mul,scale,dot]
  grind

/-- Actual numerator of the normalized weak spin value between
two coherent directions, obtained by multiplying three Pauli matrices. -/
theorem weak_pauli_numerator (i : R) (hi:i^2= -1) (n m u : V R) :
    (mul (mul (twiceProj i n) (pauli i u)) (twiceProj i m)).s =
      dot u n+dot u m-i*dot u (cross n m) := by
  dsimp [twiceProj,pauli,mul,plus,scale,dot,cross]
  grind

/-- In the 2j-fold symmetric power there are t(t−1) ordered distinct
sites and t diagonal sites. This identity gives the O(1/j) correction
to the product of two normalized spin insertions, with t=2j. -/
theorem same_site_count (t m n same : R) :
    t*(t-1)*m*n+t*same=t^2*m*n+t*(same-m*n) := by grind

/-- One tangential gravitational flux points along e2, two radial
fluxes approach e3. This Gauss rotation stiffness remains nonsingular
even at zero angular separation. -/
theorem three_axis_gauss_form (w : V R) :
    dot (cross w ⟨0,1,0⟩) (cross w ⟨0,1,0⟩)
    +2*dot (cross w ⟨0,0,1⟩) (cross w ⟨0,0,1⟩)
     =3*w.x^2+2*w.y^2+w.z^2 := by
  dsimp [cross,dot]
  grind

/-- The two opposite displacements cannot share an infinitesimal
rotation that removes the odd normal response, even when F_A=0. -/
theorem displaced_norm_sum (x y z b d : R) :
    (x^2+(y+2*b*d)^2+z^2)+(x^2+(y-2*b*d)^2+z^2)
      =2*(x^2+y^2+z^2)+8*b^2*d^2 := by grind

theorem transported_radial_signal (v d s : R) :
    dot (⟨0,1,0⟩ : V R)
      (plus (⟨v*s,-v*d,1⟩ : V R) (scale (-1) ⟨-v*s,v*d,1⟩))
       = -2*v*d := by
  dsimp [dot,plus,scale]
  grind

#print axioms projector_overlap
#print axioms weak_pauli_numerator
#print axioms three_axis_gauss_form
#print axioms transported_radial_signal
end LQG.Kinematics.SphericalMixedFluxGyro
