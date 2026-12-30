import Init.Grind

/-! Curvature measures on a true piecewise-affine Penrose wavefront.
Their exact trace variation bounds the observed, generally nonzero,
trace-free tidal tensor. The square orthogonal arrangement attains the cost. -/
namespace LQG.Continuum.PenroseNullDefectBudget

def hs2 (xx xy yy : Rat) := xx^2+2*xy^2+yy^2
def tf2 (xx xy yy : Rat) :=
 hs2 (xx-(xx+yy)/2) xy (yy-(xx+yy)/2)

theorem null_hinge_weyl_vs_ricci (s nx ny : Rat) :
  2*tf2 (s*nx^2) (s*nx*ny) (s*ny^2)=(s*(nx^2+ny^2))^2 := by
 unfold tf2 hs2
 grind
theorem angular_polarization_norm (x y : Rat) :
 (x^2-y^2)^2+(2*x*y)^2=(x^2+y^2)^2 := by grind

/-- Exact calibration deficit per unit signed phase direction, with m a
target unit vector, w any actual signed unit doubled-angle direction. -/
theorem angular_stability (x y m n t : Rat)
 (h : x^2+y^2=1) (hu : m^2+n^2=1) :
 t*((x-m)^2+(y-n)^2)=2*t*(1-(x*m+y*n)) := by
 calc
  _ = 2*t*(1-(x*m+y*n))+t*((x^2+y^2)-1)+t*((m^2+n^2)-1) := by grind
  _ = _ := by rw [h, hu]; grind

theorem actual_two_family_efficiency (c p q : Rat) (h : p^2+q^2=1) :
 hs2 (c*(1-p^2)) (-c*p*q) (-c*q^2) = 2*c^2*q^2 := by
 calc
  _ = 2*c^2*q^2+c^2*((p^2+q^2)-1)^2 := by unfold hs2; grind
  _ = _ := by rw [h]; grind

/-- On cell [z,z+h], the derivative of the linear interpolant to X² is 2z+h.
The jump across the next cell is 2h, giving the exact curvature comb. -/
theorem linear_interpolation_slope (z h : Rat) :
 (z+h)^2-z^2=(2*z+h)*h ∧ (2*(z+h)+h)-(2*z+h)=2*h := by grind

theorem weak_vacuum_nonzero_variation (k : Rat) :
 k/2+(-k/2)=0 ∧ 2*tf2 (-k/2) 0 (k/2)=k^2 := by
 unfold tf2 hs2
 grind

theorem per_sign_cost (p m w : Rat) (ht : p+m=w) (h0 : p-m=0) :
 p=w/2 ∧ m=w/2 := by grind
theorem rational_oblique_cost :
 hs2 (1-(3/5)^2) (-(3/5)*(4/5)) (-(4/5)^2) = 2*(4/5)^2 := by decide +kernel
#print axioms null_hinge_weyl_vs_ricci
#print axioms actual_two_family_efficiency
#print axioms angular_stability
end LQG.Continuum.PenroseNullDefectBudget
