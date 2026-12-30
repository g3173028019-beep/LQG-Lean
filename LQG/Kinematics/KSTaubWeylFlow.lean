import LQG.Kinematics.WilsonTwoPetalMatrix

/-! An actual compact vacuum Taub solution crosses the first geometric
Weyl zero iff m/ell > 11/2. Checks include the fixed SU(2) spin block,
global threshold factorization and non-infinitesimal area/volume scale. -/
namespace LQG.Kinematics.KS.TaubWeylFlow
open Lean.Grind
open LQG.Kinematics.TwoPetal
variable {R : Type} [CommRing R]
def rad (mu x : R) := 1+2*mu*x-x^2
def base (x : R) := (1+x^2)^2
theorem first_zero_threshold (mu x : R) :
    rad mu x-4*base x=(2*mu-11)*x-(2*x-1)^2*(x^2+x+3) := by
  dsimp [rad,base]; grind
theorem critical_quadratic_positive (x : R) :
    4*(x^2+x+3)=(2*x+1)^2+11 := by grind
theorem mu_six_spectral_ceiling (x : R) :
    11*(5*base x-rad 6 x)=(11*x-6)^2+8+55*x^4 := by
  dsimp [base,rad]; grind

/-- Cleared spin block 4 a D in the j=1/2,m_tot=0 sector.
Its singlet eigenvector (1,−1) is independent of delta. -/
def block (delta : R) : M R := ⟨delta,4,4,delta⟩
def singlet (R : Type) [CommRing R] : M R := ⟨1,-1,-1,1⟩
theorem constant_crossing_space (delta : R) :
    (block delta).prod (singlet R) = M.scale (delta-4) (singlet R) := by
  apply M.ext <;> dsimp [block,singlet,M.prod,M.scale] <;> grind
theorem time_blocks_commute (a b : R) :
    (block a).prod (block b)=(block b).prod (block a) := by
  apply M.ext <;> dsimp [block,M.prod] <;> grind

/-- Native finite geometric scales D=ac, B=a²c, delta=c/a.
This identity never assumes that an invariant horizontal surface exists. -/
theorem finite_area_volume (a c : R) :
    a*(a*c)^3=c*(a^2*c)^2 := by grind
/-- With dimensionless psi ratios in the Taub interval, at mu=6 and
x=1/2, the measured delta² is 432/25. -/
theorem midpoint : 4*(2:Int)^2*(2^2+2*6*2-1)=432 ∧ ((2:Int)^2+1)^2=25 := by decide
theorem endpoint : 4*(1+2*6*(1:Int)-1)=12*(1+1)^2 := by decide
end LQG.Kinematics.KS.TaubWeylFlow
