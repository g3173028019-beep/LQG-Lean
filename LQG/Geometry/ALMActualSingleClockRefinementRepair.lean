import LQG.Geometry.ALMActualDecoratedLongMacroFlow

/-! Positive actual multi-ray compensated-loop decorations
repair the local physical refinement drift separately for
the original dust and scalar clocks, without changing the
source or outer geometry. -/
namespace LQG.Geometry.ALMActualSingleClockRefinementRepair
open Lean.Grind

theorem multiRayExcess (wi wj ai aj s c : Rat) :
    c/3*(ai*wj+wi*aj+2*ai*aj)*s=
      c/6*((wi+2*ai)*(wj+2*aj)-wi*wj)*s := by grind

def energy (r2 r3 X V Y Z : Rat) : Rat :=
  3+r3+X+r3*V+r2*Y+Z

def daughter (r2 r3 : Rat) : Rat :=
  15+5*r3+8*r2

theorem equalDecoratedDaughter (r2 r3 : Rat) :
    energy r2 r3 8 4 8 4=daughter r2 r3 := by
  unfold energy daughter
  grind

def gradX (r3 X V : Rat) : Rat := X+3-(V+1)/r3
def gradY (r3 V : Rat) : Rat := -(V+1)/r3

theorem scalarGradientMatch (r3 : Rat) (hn : r3≠0) :
    gradX r3 19 9=2*gradX r3 8 4 ∧
    gradY r3 9=2*gradY r3 4 := by
  unfold gradX gradY
  grind

theorem dustGradientMatch (r2 r3 : Rat) (hn : r3≠0) :
    gradX r3 (19+daughter r2 r3) 9=
      2*gradX r3 8 4+daughter r2 r3 ∧
    gradY r3 9=2*gradY r3 4 := by
  unfold gradX gradY
  grind

theorem scalarPositiveParameters (r : Rat) (hr : 1≤r) (hR : r≤3) :
    1≤r ∧ 1≤9/r ∧ 1≤(19/2)/r ∧ 1≤(19/2)*r/9 := by
  have hpos : 0<r := by grind
  have h9 : 1*r≤(9:Rat) := by grind
  have h19 : 1*r≤(19/2:Rat) := by grind
  constructor
  · exact hr
  constructor
  · have hh : (1:Rat)<9/r := (Rat.lt_div_iff hpos).2 (by grind)
    exact Rat.le_of_lt hh
  constructor
  · have hh : (1:Rat)<(19/2)/r := (Rat.lt_div_iff hpos).2 (by grind)
    exact Rat.le_of_lt hh
  · have hmul := Rat.mul_le_mul_of_nonneg_left hr (by grind : (0:Rat)≤19/2)
    grind

theorem scalarEndpoints (r2 r3 : Rat)
    (ha : (7/5:Rat)≤r2) (hb : r2≤3/2)
    (hc : (17/10:Rat)≤r3) (hd : r3≤9/5) :
    energy r2 r3 19 9 19 (361/36)<4*daughter r2 r3 ∧
    4*daughter r2 r3<energy r2 r3 19 9 (779/9) (361/36) := by
  unfold energy daughter
  grind

def dustEnergy (r2 r3 x : Rat) : Rat :=
  let X:=19+daughter r2 r3
  energy r2 r3 X 9 (9*x+(X-x)/9) (x*(X-x)/9)

theorem dustEndpoints (r2 r3 : Rat)
    (ha : (7/5:Rat)≤r2) (hb : r2≤3/2)
    (hc : (17/10:Rat)≤r3) (hd : r3≤9/5) :
    dustEnergy r2 r3 1<4*daughter r2 r3 ∧
    4*daughter r2 r3<dustEnergy r2 r3 4 := by
  have hB : (347/10:Rat)≤daughter r2 r3 ∧ daughter r2 r3≤36 := by
    unfold daughter
    grind
  have hX : (537/10:Rat)≤19+daughter r2 r3 ∧
      19+daughter r2 r3≤55 := by grind
  have hU : 0≤9+((19+daughter r2 r3)-1)/9 := by grind
  have hL : (41:Rat)≤36+((19+daughter r2 r3)-4)/9 := by grind
  have hUpper := Rat.mul_le_mul_of_nonneg_right hb hU
  have hLower := Rat.mul_le_mul_of_nonneg_right ha (by grind : 0≤36+((19+daughter r2 r3)-4)/9)
  unfold dustEnergy energy
  grind

theorem kuhnGramDet (x y : Rat) :
    let z: Rat:= -2-x-y
    4+2*x*y*z-z^2-2*x^2-2*y^2 =
      4+2*x*y*(-2-x-y)-(-2-x-y)^2-2*x^2-2*y^2 := by grind

theorem dustPositiveParameter (r2 r3 x : Rat)
    (ha : (7/5:Rat)≤r2) (hc : (17/10:Rat)≤r3)
    (hx : 1≤x) (hX : x≤4) :
    1≤(19+daughter r2 r3-x)/9 := by
  unfold daughter
  grind

end LQG.Geometry.ALMActualSingleClockRefinementRepair
