/- The actual smooth isotropic Han-Li-Liu positive dust branch
   (beta=1,Lambda=0), with sin^2 b=1/16; coefficient arithmetic
   and exact high-spin/Planck area-clock scaling. -/
namespace LQG.Geometry.HLLSharpAreaVelocity
open Lean.Grind
-- f(x)=x(1-2x), x=1/16, f=7/128>0;
-- f'(b)=2 sin b cos b (1-4x), sin^2 b=1/16.
theorem actual_regular_branch :
 (16:Int)-2=14 ∧ 14*128=7*256 ∧ 7>0 ∧
 (16:Int)-4=12 ∧ 2*12=3*8 ∧
 3*3*15=135 ∧ 32*32=1024 := by decide +kernel
variable {R:Type} [CommRing R]
theorem actual_branch_derivative (s c x:R) (hs:4*s=1) (hx:16*x=1) :
 8*(2*s*c*(1-4*x))=3*c := by
 grind
-- If t^2=k and h=h0/k, H_h=H_0/t, A_h=A_0/k,
-- then the actual commutator derivative in effective time is
-- the original Planck-unit derivative multiplied by 1/t.
theorem clock_area_factor (t q r:R) (hq:q*t*t=1) (hr:r*t=1):
 t*q=r := by
 calc
  t*q = (r*t)*(t*q) := by rw [hr]; grind
  _ = r := by grind
-- In a cube, P is the common area density of the three faces and
-- the local volume scales as P^(3/2). Clearing the first derivative:
theorem isotropic_area_volume_law (a d:R):
 2*(3*a*a*d)=3*a*(2*a*d) := by grind
#print axioms actual_regular_branch
#print axioms actual_branch_derivative
#print axioms clock_area_factor
#print axioms isotropic_area_volume_law
end LQG.Geometry.HLLSharpAreaVelocity
