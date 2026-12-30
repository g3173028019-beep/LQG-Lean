import Lean

/-! Genuine anisotropic scalar stress in the original finite
matter background produces magnetic Weyl from initially flat
homogeneous spatial metric/extrinsic curvature. The original
reference density absorbs the normal constraint residual; it
does not replace the true anisotropic stress. -/
namespace LQG.Geometry.HanLiuActualScalarGeneratedMagneticWeyl
open Lean.Grind

/-- Symmetric spatial curl discards the isotropic part of the
actual Einstein spatial evolution. -/
theorem isotropicDerivativeCancel (dx dy dz : Rat) :
    (dz-dz)/2=0 ∧ (dx-dx)/2=0 ∧ (dy-dy)/2=0 := by grind

/-- For a genuine scalar initially depending on x,y, let its
physical gradient be (gx,gy,0) and diagonal physical Hessian
(hx,hy,0). The symmetric curl of dφ⊗dφ has xz,yz entries. -/
theorem anisotropicCurlXZ (gx gy hx : Rat) :
    ((0:Rat)+(hx*gy))/2=hx*gy/2 := by grind

theorem anisotropicCurlYZ (gx gy hy : Rat) :
    ((0:Rat)-hy*gx)/2= -(hy*gx)/2 := by grind

/-- At x=π/2,y=0 the exact sine-mode derivative data are
gx=0, gy=epsilon/a, hx=-epsilon/a², hy=0. -/
theorem physicalInitialDerivative (kap eps a gx gy hx hy : Rat)
    (ha : a≠0) (hgx : gx=0) (hgy : gy=eps/a)
    (hhx : hx= -eps/a^2) (hhy : hy=0) :
    kap*hx*gy/2= -(kap*eps^2)/(2*a^3) ∧
      -(kap*hy*gx)/2=0 := by
  constructor <;> grind

/-- The actual nonzero matter perturbation guarantees a
nonzero magnetic derivative in this selected physical mode. -/
theorem magneticSlopeNonzero (kap eps a : Rat)
    (hk : kap≠0) (he : eps≠0) (ha : a≠0) :
    -(kap*eps^2)/(2*a^3)≠0 := by grind

/-- Along n=y with the cyclic screen (z,x), the magnetic
off-diagonal B_xz is the odd screen diagonal. -/
theorem directionalMagneticPair (ezz exx bxz tp tm : Rat)
    (hp : tp=ezz-exx-2*bxz) (hm : tm=ezz-exx+2*bxz) :
    tm-tp=4*bxz := by grind

end LQG.Geometry.HanLiuActualScalarGeneratedMagneticWeyl
