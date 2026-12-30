import Init.Grind
/-! Which outside measurement distinguishes the smooth vacuum radiation
histories invisible to an entire old length-Regge / free scalar stencil?
Tree-level four-scalar scattering records the Rosen inverse-screen curve;
vacuum fixes its missing affine clock. Core algebra in two transverse
dimensions; Fourier inversion and nonlinear uniqueness are analytical. -/
namespace LQG.Continuum.ReggeFourScalarScreen
theorem physical_phase_det (x y z w : Rat) :
 (x*x-z*z)*(y*y-w*w)-(x*y-z*w)^2= -(x*w-y*z)^2 := by grind
theorem screen_area_clock (D a b c d : Rat) :
 (D*a)*(D*d)-(D*b)*(D*c)=D^2*(a*d-b*c) := by grind
theorem vacuum_schwarzian_trace (p pd a b c d ad dd : Rat) :
 2*pd+ad+dd-p*(2*p+a+d)+((p+a)^2+2*b*c+(p+d)^2)/2 =
 (2*pd-p^2)+(ad+dd)+(a^2+2*b*c+d^2)/2 := by grind
theorem common_momentum_conserves (p x y z w : Rat) :
 p+p-p-p=0 ∧ x-x-z+z=0 ∧ y-y-w+w=0 := by grind
theorem indefinite_actual_example :
 (8:Int)*(-3)-5^2= -49 := by decide +kernel
#print axioms physical_phase_det
#print axioms vacuum_schwarzian_trace
end LQG.Continuum.ReggeFourScalarScreen
