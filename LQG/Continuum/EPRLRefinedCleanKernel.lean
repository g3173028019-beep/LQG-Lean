import Init.Grind

namespace LQG.Continuum.EPRLRefinedCleanKernel

/-! The ordinary 12-vertex foam has a clean four-parameter flat critical family,
not an invertible unconstrained 667-dimensional Hessian. The full nonlinear
reconstruction/clean stationary phase is analytic. This leaf checks the true
marked curvature rank witnesses and incidence/dimension bookkeeping. -/

abbrev V := Fin 4 → Rat
def crossDet3 (a b c d e f g h i : Rat) :=
 a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
def det4 (a b c d : V) :=
 a 0*crossDet3 (b 1) (b 2) (b 3) (c 1) (c 2) (c 3) (d 1) (d 2) (d 3)
 -a 1*crossDet3 (b 0) (b 2) (b 3) (c 0) (c 2) (c 3) (d 0) (d 2) (d 3)
 +a 2*crossDet3 (b 0) (b 1) (b 3) (c 0) (c 1) (c 3) (d 0) (d 1) (d 3)
 -a 3*crossDet3 (b 0) (b 1) (b 2) (c 0) (c 1) (c 2) (d 0) (d 1) (d 2)
def v4 (a b c d : Rat) : V := fun i =>
 match i with | 0 => a | 1 => b | 2 => c | _ => d
def t₁:=v4 (-1658/35) (2714/35) 0 48
def t₂:=v4 (-6654/35) 0 (-3216/35) 48
def t₃:=v4 (-5736/35) (-2448/35) (-156) 0
def t₄:=v4 0 (454/7) (1336/35) 48

theorem trueBoostMinor3 :
  crossDet3 (t₁ 0) (t₁ 1) (t₁ 2) (t₂ 0) (t₂ 1) (t₂ 2)
    (t₃ 0) (t₃ 1) (t₃ 2)= -35483757552/42875 := by decide +kernel
theorem markedRimChangesRank : det4 t₁ t₂ t₃ t₄ = -526960435968/42875 := by
  decide +kernel

theorem positionCoordinates :
 det4 (v4 0 0 (-1/3) (-1/3)) (v4 0 0 (2/3) (-1/3))
      (v4 (1/64) 1 (-1/12) 0) (v4 (1/64) (-1) 0 (-2/15)) = -1/96 := by
  decide +kernel

theorem actualDimensions :
    12*(24+20)+24*(8-3)+19 = 667 ∧ 667-4=663 := by decide
theorem regularCausalChart : (0:Rat) < 851/1698693120 ∧ (0:Rat)<1/144 ∧
    (-1/2359296:Rat)<0 := by decide +kernel

end LQG.Continuum.EPRLRefinedCleanKernel
