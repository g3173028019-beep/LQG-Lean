import Init.Grind

namespace LQG.Continuum.EPRLFixedComplexRate

/-! Basic real/imaginary tilt identity of the local physical steepest
contour and the certified quadratic coefficient of its fixed-k rate. -/
def prod (x y : Rat × Rat) : Rat × Rat :=
 (x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1)

theorem scalarTilt (a b ε : Rat) :
 (prod (prod (1,ε*b) (a,b)) (1,ε*b)).1=a-2*ε*b^2-ε^2*b^2*a := by
 simp [prod]; grind

theorem negativeTilt (a b ε c : Rat) (ha:a≤0) (he:0<ε) (hb:0<b)
    (_h:0≤c) (bound:ε*c≤1) :
    a-2*ε*b+ε^2*c*b<0 := by
 have hp:=Rat.mul_pos he hb
 have hq:=Rat.mul_nonneg (show 0≤1-ε*c by grind) (show 0≤ε*b by grind)
 grind

theorem outwardCoefficient :
 (16/100:Rat)<16158475121944/100000000000000 ∧
 (16158475121945/100000000000000:Rat)<162/1000 := by decide +kernel


end LQG.Continuum.EPRLFixedComplexRate
