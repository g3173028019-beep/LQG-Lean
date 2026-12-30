import Std

/-! Exact curved comoving Einstein–Brown dust with finite reference
Λ, true original nonlinear tube with cosmological zero-order term,
and same-space fixed-Planck homothety with λ_phys=λ_ref/R².
The original-word stability and actual physical comparison are in note. -/
namespace LQG.Canonical.CubicDustBrownCosmologicalCurve

/-- Genuine planar vacuum/dust normal pressure equation with Λ. -/
theorem radialPressure (B U W m Lambda acc : Rat) (hb : B≠0)
    (hU : U^2=W^2+2*m/B+Lambda*B^2/3)
    (ha : acc= -m/B^2+Lambda*B/3) :
    -2*acc/B-(U^2-W^2)/B^2= -Lambda := by grind

/-- True longitudinal and transverse pressure equation; H_x U/B
contains the actual W' term and divisible dust mass coefficient. -/
theorem transversePressure (A B Wprime m M1 Lambda accB accA mix : Rat)
    (hA : A≠0) (hB : B≠0)
    (ha : accA= -M1/B^2+2*m*A/B^3+Lambda*A/3)
    (hb : accB= -m/B^2+Lambda*B/3)
    (hm : mix=Wprime/(A*B)+M1/(A*B^2)-m/B^3+Lambda/3) :
    -accB/B-mix+Wprime/(A*B)-accA/A= -Lambda := by
  rw [hb,hm,ha]
  grind

/-- Exact Einstein scalar constraint with cosmological addition. -/
theorem scalarDensity (A B W Wprime m M1 Lambda U mix : Rat)
    (hA : A≠0) (hB : B≠0)
    (hU : U^2=W^2+2*m/B+Lambda*B^2/3)
    (hm : mix=Wprime/(A*B)+M1/(A*B^2)-m/B^3+Lambda/3) :
    -4*Wprime/(A*B)-2*W^2/B^2+4*mix+2*U^2/B^2 =
      4*M1/(A*B^2)+2*Lambda := by
  rw [hm,hU]
  grind

/-- The original cosmological volume contribution retains the exact
scalar homothety when the actual physical λ is simultaneously scaled. -/
theorem cosmologicalHomothety (R c V lam physLam physC : Rat) (hR : R≠0)
    (hl : physLam*R^2=lam) (hc : physC=R*c+physLam*R^3*V) :
    physC=R*(c+lam*V) := by grind

/-- Finite physical ruler-area tidal coefficient, after subtracting
the actual common expansion, including the true cosmological tide. -/
theorem matchedTidal (B U W m Lambda T lengthDiff areaDiff : Rat)
    (hU : U^2=W^2+2*m/B+Lambda*B^2/3)
    (hl : lengthDiff=T*U)
    (ha : areaDiff=2*T^2*(W^2+m/B+2*Lambda*B^2/3)) :
    areaDiff-2*T*U*lengthDiff=2*T^2*(-m/B+Lambda*B^2/3) := by grind

/-- The genuine acceleration threshold is Λ B³>3m, for B>0. -/
theorem tidalPositive (B m Lambda : Rat) (hb : 0<B) (h : 3*m<Lambda*B^3) :
    0< -m/B+Lambda*B^2/3 := by
  have hp := Rat.mul_pos (show 0<(3:Rat) by decide) hb
  have eq : (3*B)*(-m/B+Lambda*B^2/3)=Lambda*B^3-3*m := by grind
  have h1 : 0<(3*B)*(-m/B+Lambda*B^2/3) := by rw [eq]; grind
  by_cases hz : 0< -m/B+Lambda*B^2/3
  · exact hz
  · have hn : -m/B+Lambda*B^2/3≤0 := by grind
    have ho := Rat.mul_le_mul_of_nonneg_left hn (Rat.le_of_lt hp)
    grind

#print axioms radialPressure
#print axioms transversePressure
#print axioms scalarDensity
#print axioms cosmologicalHomothety
#print axioms matchedTidal
#print axioms tidalPositive
end LQG.Canonical.CubicDustBrownCosmologicalCurve
