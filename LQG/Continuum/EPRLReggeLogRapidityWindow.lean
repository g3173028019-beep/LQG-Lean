import Init.Grind

/-! Explicit safe exponents for a genuinely growing rapidity K5 channel.
Finite arithmetic for the physical Möbius ray map and Gaussian shear. -/
namespace LQG.Continuum.EPRLReggeLogRapidityWindow
def delta : Rat := 1/100
def kappa : Rat := 1/4000
theorem growing_window_margins :
 2*delta-6*kappa=37/2000 ∧ -1/2+17*delta= -33/100 ∧
 -3+10*delta+6*kappa+16*delta= -5477/2000 := by decide +kernel

theorem true_ray_mobius_inverse (u v z t : Rat) :
 (z+u+u*v*z)-u*(1+v*z)=z ∧
 (1+u*v)*(1+v*z)-v*(z+u+u*v*z)=1 := by grind

theorem gaussian_completed_square (a b x y z : Rat) (h : (a+b)*z=a*x+b*y) :
 (a+b)*(a*(z-x)^2+b*(z-y)^2)=a*b*(x-y)^2 := by
 have hh : (((a+b)*z-(a*x+b*y))^2)=0 := by rw [h]; grind
 grind

theorem logarithmic_normalization_at_physical_gamma :
 4*kappa/(4/3:Rat)=3/4000 ∧ 2*16+0=32 := by decide +kernel
#print axioms true_ray_mobius_inverse
#print axioms gaussian_completed_square
end LQG.Continuum.EPRLReggeLogRapidityWindow