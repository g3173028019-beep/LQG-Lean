import Std
namespace LQG.Canonical.CubicDustFourConstraintBlock
def det3 (a b c d e f g h i : Int) : Int := a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
def det4 (p q r a b c : Int) : Int := -p*det3 p a c q 0 b r b 0 + q*det3 p 0 c q a b r c 0 - r*det3 p 0 a q a 0 r c b
def disc (x y z : Int) : Int := x^2+y^2+z^2-2*(x*y+y*z+z*x)
theorem opposite_products (p q r a b c : Int) : det4 p q r a b c = disc (p*b) (q*c) (r*a) := by
  unfold det4 det3 disc
  grind
theorem mixed (x y w : Int) : disc x y (-w) = (x-y)^2+w^2+2*w*(x+y) := by unfold disc; grind
theorem odd_count (n : Int) : 4*n^3-4*(3*n-2)-2*(4*(n-1)) = 4*n^3-20*n+16 := by grind
theorem even_count (n : Int) : 4*n^3-4*(3*n+2)-2*(7*(n-2)) = 4*n^3-26*n+20 := by grind
example : det4 0 0 (-2) (-4) 0 0 = 64 := by decide
end LQG.Canonical.CubicDustFourConstraintBlock
