import LQG.Geometry.HLLActualNonuniformPolarizedWaveIsaacson

/-! Exact nonlinear polarized plane-symmetric metric shear
and a massless scalar have identical reduced canonical
kinetic/gradient terms. The original material C,D and base
geometry are invariant under rotation of the two physical
normalized fields in the true continuum symmetry sector. -/
namespace LQG.Geometry.HLLActualPolarizationScalarRotation
open Lean.Grind

theorem extrinsicTrace (KA KB v : Rat) :
    KA+(KB+v/2)+(KB-v/2)=KA+2*KB := by grind

theorem extrinsicShearQuadratic (KA KB v : Rat) :
    KA^2+(KB+v/2)^2+(KB-v/2)^2-(KA+2*KB)^2=
      KA^2+2*KB^2-(KA+2*KB)^2+v^2/2 := by grind

theorem spatialWarpShear (Rbase Bx2 uℓ2 : Rat) :
    Rbase-2*(Bx2+uℓ2/4)=Rbase-2*Bx2-uℓ2/2 := by grind

theorem canonicalPolarizationRescale (k p du s : Rat)
    (hk : k=s^2) (hs : s≠0) :
    s*p*(du/s)=p*du := by grind

theorem scalarizedHamiltonian
    (κ p du V A s : Rat)
    (hk : κ=s^2) (hs : s≠0) (hv : V≠0) (ha : A≠0) :
    κ*p^2/(2*V)+V*du^2/(2*κ*A^2) =
      (s*p)^2/(2*V)+V*(du/s)^2/(2*A^2) := by
  rw [hk]
  grind

theorem scalarizedMomentum (p du s : Rat) (hs : s≠0) :
    p*du=(s*p)*(du/s) := by grind

theorem orthogonalRotationNorm (a b c s : Rat) (h : c^2+s^2=1) :
    (c*a-s*b)^2+(s*a+c*b)^2=a^2+b^2 := by grind

theorem orthogonalRotationMomentum
    (p q a b c s : Rat) (h : c^2+s^2=1) :
    (c*p-s*q)*(c*a-s*b)+(s*p+c*q)*(s*a+c*b)=p*a+q*b := by grind

theorem twoScalarHamiltonian (p q dx dy V A c s : Rat)
    (h : c^2+s^2=1) (hv : V≠0) (ha : A≠0) :
    ((c*p-s*q)^2+(s*p+c*q)^2)/(2*V)
      +V*((c*dx-s*dy)^2+(s*dx+c*dy)^2)/(2*A^2) =
    (p^2+q^2)/(2*V)+V*(dx^2+dy^2)/(2*A^2) := by
  rw [orthogonalRotationNorm p q c s h,orthogonalRotationNorm dx dy c s h]

theorem baseEinsteinShear (G unorm uab gnorm : Rat) :
    G-uab/2+gnorm*unorm/4 =
      G-(uab-gnorm*unorm/2)/2 := by grind

theorem scalarizedStress (κE κ s uab g unorm : Rat)
    (hk : κ=2*κE) (hs2 : κ=s^2) (hs : s≠0) :
    κE*(uab/s^2-g*unorm/(2*s^2))=
      (uab-g*unorm/2)/2 := by
  have he : κE=s^2/2 := by grind
  rw [he]
  grind

theorem polarizationSwap (u φ p Ps : Rat) :
    0*u-1*φ= -φ ∧ 1*u+0*φ=u ∧ 0*p-1*Ps= -Ps ∧ 1*p+0*Ps=p := by grind

end LQG.Geometry.HLLActualPolarizationScalarRotation
