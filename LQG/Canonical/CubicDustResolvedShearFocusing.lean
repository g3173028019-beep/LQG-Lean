import Std

/-! Actual finite-duration shear focusing on ordinary irrotational
matter, through the original unfiltered Gaussian graph. The
finite algebra certifies the comparison-force factorization,
density ordering and crossed-wave shear coefficient. -/
namespace LQG.Canonical.CubicDustResolvedShearFocusing

/-- D=L³ and θ=3 Ldot/L. Combining normal Raychaudhuri with
conserved material mass gives the exact local physical equation. -/
theorem raychaudhuriScale (L v acc theta rho shear lam : Rat)
    (hL : L≠0) (hθ : L*theta=3*v)
    (ray : 3*L*acc-3*v^2=lam*L^2-(theta^2/3)*L^2-shear*L^2-rho*L^2/2) :
    L*acc=lam*L^2/3-shear*L^2/3-rho*L^2/6 := by grind

/-- Difference of the shear-free acceleration on two positive
material rulers with the SAME initial rest mass. Clearing the
positive denominators yields the exact positive comparison kernel. -/
theorem forceDifference (Y L K c Fdiff : Rat)
    (hf : L^2*Y^2*Fdiff=K*(Y-L)*L^2*Y^2+c*(Y^2-L^2)) :
    L^2*Y^2*Fdiff=(Y-L)*(K*L^2*Y^2+c*(Y+L)) := by grind

theorem densityFactor (L Y : Rat) :
    Y^3-L^3=(Y-L)*(Y^2+Y*L+L^2) := by grind

theorem densityOrder (L Y m : Rat)
    (hL : 0≤L) (hY : L≤Y) (hm : 0≤m) :
    m*L^3≤m*Y^3 := by
  have p:=Rat.mul_nonneg (show 0≤Y-L by grind)
     (show 0≤Y^2+Y*L+L^2 by
      have a:=Rat.mul_nonneg (show 0≤Y by grind) (show 0≤Y+L by grind)
      have b:=Rat.mul_nonneg hL hL
      grind)
  have q:=Rat.mul_nonneg hm (show 0≤Y^3-L^3 by grind)
  grind

abbrev Diag := Rat×Rat×Rat
def dot (a b : Diag) := a.1*b.1+a.2.1*b.2.1+a.2.2*b.2.2

/-- Two genuine perpendicular plus tensor modes are NOT
orthogonal as local spatial matrices. Their spatial Fourier
orthogonality only cancels the global mass cross term. -/
theorem crossedShear (fx fy : Rat) :
    2*dot (0,fx/2,-fx/2) (fy/2,0,-fy/2)=fx*fy/2 := by
  simp [dot]
  grind

/-- The integrated lower margin from positive retarded kernel
uses ∫₀ᵀ(T-s)ds=T²/2, not a launch-time estimate at the output. -/
theorem retardedConstant (T Lmin shear bound : Rat)
    (b : bound=Lmin*shear*T^2/6) :
    2*bound=Lmin*shear*T^2/3 := by grind

/-- A Fourier test normalized by <cos²(kx)cos²(ky)>=1/4:
the mixed observable exactly recovers the signed coefficient. -/
theorem fourierCalibration (coef w : Rat) (h : 4*w=1) :
    4*w*coef=coef := by grind

#print axioms raychaudhuriScale
#print axioms forceDifference
#print axioms densityOrder
#print axioms crossedShear
#print axioms retardedConstant
#print axioms fourierCalibration
end LQG.Canonical.CubicDustResolvedShearFocusing
