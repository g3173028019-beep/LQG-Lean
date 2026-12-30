import Std

namespace LQG.Canonical.CubicDustMaterialFaces

/-- Area normal of a material parallelogram (x-deformation in y,z).
u,v are its normal-coordinate shear components. -/
theorem crossTransform (ax ay az bx by_ bz u v : Rat) :
    (ay+u*ax)*(bz+v*bx)-(az+v*ax)*(by_+u*bx) =
    (ay*bz-az*by_)-u*(az*bx-ax*bz)-v*(ax*by_-ay*bx) ∧
    (az+v*ax)*bx-ax*(bz+v*bx)=az*bx-ax*bz ∧
    ax*(by_+u*bx)-(ay+u*ax)*bx=ax*by_-ay*bx := by grind

/-- Dimensions scaled by the normal FLRW scale factor a;
gyy=gzz=1 and the measured yz-area fixes gyz=0.
g is the common measured vertical area. The sign choices of gxy,gxz
cannot change the reconstructed determinant. -/
theorem axisGram (m g xy xz : Rat)
    (hxy : 1+m^2-xy^2=g^2) (hxz : 1+m^2-xz^2=g^2) :
    ((1+m^2)-xy^2-xz^2)=2*g^2-1-m^2 := by grind

theorem varianceDeficit (m g d : Rat) (hd : d=1+m^2/2-g^2) :
    2*g^2-1-m^2=1-2*d := by grind

/-- The simple 2/π<2/3 bound already rules out every positive
constant Gram matrix at this physically realisable example M=27. -/
theorem largeStretch : (2*(1+2*(27:Rat)/3)^2)<1+27^2 := by decide +kernel

/-- Sin/cos shear averaged over opposite quadratures; full transverse
directional gradient must be retained even when its x derivative
vanishes exactly in the unperturbed FLRW probe. -/
theorem angleMoments (A B C m s c : Rat) (hc : s^2+c^2=1) :
    (A+m*(B*c+C*s))^2 + (A+m*(-B*c-C*s))^2 +
    (A+m*(-B*s+C*c))^2 + (A+m*(B*s-C*c))^2 =
    4*A^2+2*m^2*(B^2+C^2) := by
  calc
    _=4*A^2+2*m^2*(B^2+C^2)*(s^2+c^2) := by grind
    _=_ := by rw [hc]; grind

end LQG.Canonical.CubicDustMaterialFaces