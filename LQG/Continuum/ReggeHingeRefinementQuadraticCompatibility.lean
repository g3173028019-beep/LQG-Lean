import Init.Grind
namespace LQG.Continuum.ReggeHingeRefinementQuadraticCompatibility

def x : Rat := -85280/9171789
def y : Rat := 98680/9171789
def z : Rat := 2920/9171789

def symmetryForm (aa ab ac bb bc cc : Rat) : Rat :=
  aa*x^2+2*ab*x*y+2*ac*x*z+bb*y^2+2*bc*y*z+cc*z^2

theorem reducedValue : x+y+z=320/179839 := by decide +kernel

theorem derivativeB :
  2*((-3/2)*x+(9/2)*y+(3/2)*z) -
   symmetryForm (590239/280) (-204/7) (2089/2)
      (-148859/280) (-40349/140) (21373/56) =
    1644976800/226394461447 := by decide +kernel

theorem derivativeC :
  2*(-3*x+3*z) -
   symmetryForm (13600/7) (12559/20) 0
      (20443/140) (-5609/20) (-39793/35) =
    113761280/226394461447 := by decide +kernel

end LQG.Continuum.ReggeHingeRefinementQuadraticCompatibility
