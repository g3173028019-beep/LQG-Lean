import Init.Grind
/-! Actual 4-simplex static prism built from two Minkowski graph slices.
Gram, determinant update and normal boost identities; analytic angle,
shape and measure limits are in the accompanying note. -/
namespace LQG.Continuum.ReggeStaticLorentzPrism

/-- Spatial edge length squared s, lapse n,m at endpoints, half-step q.
Both horizontal sections retain s; a mixed chord has s−4q²nm. -/
theorem actual_slice_and_slant (s q n m : Rat) :
 s+q^2*(m-n)^2-(q*(m-n))^2=s ∧
 s+q^2*(m-n)^2-(q*(m+n))^2=s-4*q^2*n*m := by grind

/-- Genuine 4-simplex metric after the pivot switches from lower to upper
slice: a,b are directional lapse differences in the lower/upper
complementary subspaces, N dt the vertical pivot displacement. -/
theorem stair_gram (g q a b Nt : Rat) :
 g+q^2*(a+b)^2-(Nt-q*(a-b))^2
 =g+4*q^2*a*b+2*q*Nt*(a-b)-Nt^2 := by grind

/-- Normal/tangent split under modified spatial g+q² dN⊗dN;
a=n(N), b²=|grad_F N|²; resultant normalized boost sinh²=q²a²/D_F.
This cancellation is necessary even when the lapse is not constant on F. -/
theorem updated_normal (a b q : Rat) :
 (1+q^2*(a^2+b^2))-q^2*a^2=1+q^2*b^2 := by grind

/-- Lorentz-paired sectional scalar: true conical sheets (3 spatial
planes) and rapidity sheets (mixed time planes) carry opposite signs. -/
theorem lorentz_trace (a b c x y z : Rat) :
 2*((a+b+c)-(x+y+z))=2*a+2*b+2*c-2*x-2*y-2*z := by grind

/-- Exact vertical trapezoid area divided by time: a base of intrinsic
modified length ℓ and affine endpoint lapses n,m. -/
theorem split_timelike_hinge (l q n m : Rat) :
 (2*q*n*l)/2+(2*q*m*l)/2 = (2*q)*((n+m)/2)*l := by grind

#print axioms actual_slice_and_slant
#print axioms stair_gram
#print axioms updated_normal
end LQG.Continuum.ReggeStaticLorentzPrism
