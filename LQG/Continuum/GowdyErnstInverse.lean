import Init.Grind
/-! Norm–twist current and compact-lift obstruction for an inverse problem
in the four-dimensional compact Gowdy vacuum family. -/
namespace LQG.Continuum.GowdyErnstInverse

def current (c d w f u v : Rat) :=
 ((c*w+d)^2-(c*f)^2)*u+2*(c*w+d)*c*f*v

theorem transformed_twist_period (c d w f u v : Rat) :
 current c d w f u v =
 d^2*u+2*c*d*(w*u+f*v)+
 c^2*((w^2-f^2)*u+2*w*f*v) := by
 unfold current
 grind

def period (c d jm jz jp : Rat) := d^2*jm+2*c*d*jz+c^2*jp

theorem compact_lift_roots (c d jz jp : Rat) :
 period c d 0 jz jp=0 ↔ c=0 ∨ 2*d*jz+c*jp=0 := by
 have h : period c d 0 jz jp = c*(2*d*jz+c*jp) := by
  unfold period
  grind
 rw [h]
 grind

theorem genuine_two_branches (c d j : Rat) (hj : j≠0) :
 period c d 0 j 0=0 ↔ c=0 ∨ d=0 := by
 rw [compact_lift_roots]
 grind

theorem derivative_current_even_seed (p wp w tx : Rat) :
 (1+wp*p/2)+w*tx/2 = 1+(wp*p+w*tx)/2 := by grind

theorem reflected_currents (f w ft wt : Rat) :
 ( (-w)^2-f^2)*(-wt)+2*(-w)*f*ft =
 -((w^2-f^2)*wt+2*w*f*ft) := by grind

theorem distinct_at_calibration (f w a b : Rat)
 (ha : a*(f^2+w^2)=b) :
 a*f^2+a*w^2=b := by grind

#print axioms transformed_twist_period
#print axioms compact_lift_roots
#print axioms genuine_two_branches
end LQG.Continuum.GowdyErnstInverse
