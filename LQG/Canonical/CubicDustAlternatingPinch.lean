import Std

namespace LQG.Canonical.CubicDustAlternatingPinch

/-- u=(K_p)/2, w=(K_d)/2. Local Lorentz products use a same-layer
volume and same-layer K insertions; the inter-layer Euclidean sine
must NOT be copied into them. -/
theorem twoLayerLorentz (p d u w : Rat) :
    ((p+d)*(u+w)^2+(p-d)*(u-w)^2)/2 =
    p*(u^2+w^2)+2*d*u*w := by grind

/-- At b=0, w=0 and w_b=cos(2a)/2: the odd-layer response of
the real Lorentz sum is d*u*cos(2a), before dividing by sqrt(f). -/
theorem lorentzSlope (d u c : Rat) : 2*d*u*(c/2)=d*u*c := by grind

/-- t=sin(a)^2 with 2(1+B)t=1. The local curvature coefficient
is exactly the static cosmological coefficient, not merely nonnegative. -/
theorem staticCurvature (B t : Rat) (ht : 2*(1+B)*t=1) :
    (1+B)*t*(1-t)-B*t = t/2 := by grind

theorem growthSignFactor (B t : Rat) (ht : 2*(1+B)*t=1) :
    (1+B)*(1-2*t)-2*B = -B := by grind

/-- Computationally no local clock mass is lost when alternate
proper volumes approach zero. x=linear cell size, l=Lambda/3. -/
theorem staticLayerMass (x d l B t : Rat) (hx : x ≠ 0) (hb : B ≠ 0)
    (h : (1+B)*t*(1-t)-B*t=3*B*l*x^2) :
    ((2*x+(x^2+d)/x)*((1+B)*t*(1-t)-B*t))/(3*B)
      -l*(x^2+d)*x = 2*l*x^3 := by
  rw [h]
  grind

/-- Optical-volume pinch is a local volume loss, not a total-volume
recollapse. Reversing the sign of d interchanges material layers. -/
theorem localGlobalVolume (x p d : Rat) :
    ((p+d)*x+(p-d)*x)/2=p*x ∧ ((p+d)*x-(p-d)*x)=2*d*x := by
  constructor <;> grind

end LQG.Canonical.CubicDustAlternatingPinch
