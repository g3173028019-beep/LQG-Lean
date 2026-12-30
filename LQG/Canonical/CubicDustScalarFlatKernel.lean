import Std
namespace LQG.Canonical.CubicDustScalarFlatKernel
def q (a b c : Int) : Int := a*b+b*c+c*a
def pol (a b c x y z : Int) : Int := q (a+x) (b+y) (c+z)-q a b c-q x y z
example : 2*q 1 (-3) (-3) = 6 := by decide
example : pol (-3) (-3) (-3) 1 (-3) (-3) = 30 := by decide
example : (2*q 1 (-3) (-3)-pol (-3) (-3) (-3) 1 (-3) (-3) : Int) = -24 := by decide
example : ((-24 : Rat)/65536) = (-3)/8192 := by decide +kernel
end LQG.Canonical.CubicDustScalarFlatKernel
