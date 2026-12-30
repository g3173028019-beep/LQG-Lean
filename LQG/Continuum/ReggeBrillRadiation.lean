import Init.Grind
/-! Exact independent compact Brill-pulse benchmarks. Length-constraint
consistency, the conformal elliptic problem and linearized null evolution
are justified analytically in the companion note, not as Lean axioms. -/
namespace LQG.Continuum.ReggeBrillRadiation
open Std Lean.Grind
variable {R : Type} [CommRing R]
theorem radial_source (k : R) :
    3+12*k+4*k*(k-1)=(2*k+1)*(2*k+3) := by grind
theorem quadrupole_inverse (k : R) :
    (2*k+2)*(2*k+3)-6=2*k*(2*k+5) := by grind
theorem axial_screen (s c x y : R) (n : c^2+s^2=1) :
    (c*x)^2+s^2*(x^2+y^2)-y^2=x^2-c^2*y^2 := by grind

/-- Integer-scaled coefficients indexed by powers of r squared.
The accompanying replay derives them directly from (1-r²)^10. -/
def u0 : List Int := [-1,-11,165,-825,2310,-4158,5082,-4290,2475,-935,209,-21]
def u2 : List Int := [0,74364290,-796760250,3718214500,-10140585000,18019039500,-21863101260,18372354000,-10567557000,3983801250,-889138250,89237148]
def s0 : List Int := [1,-50,525,-2520,6930,-12012,13650,-10200,4845,-1330,161]
def s2 : List Int := [0,20,-240,1200,-3360,5880,-6720,5040,-2400,660,-80]
def den : Nat := 294362129962575675
def radialDot (a b : List Int) : Int :=
  (a.zipIdx.map fun (x,i) =>
    (b.zipIdx.map fun (y,j) => x*y*Int.ofNat (den/(2*(i+j)+3))).sum).sum
theorem constraint_moments :
    radialDot u0 s0=3392543127502848 ∧
    radialDot u2 s2=7167160823043430809600 := by decide +kernel
def mass : Rat := 274877906944/2623548395388375
theorem constraint_mass :
    (2*(3392543127502848:Rat)/(294362129962575675*132*2) +
     2*7167160823043430809600/(5*294362129962575675*557732175))=mass := by decide +kernel

/-- Integrals of x^(2n)(1-x²)^k over the full unit interval [-1,1].
Their integration-by-parts recurrences avoid expanded, cancelling powers. -/
def beta0 : Nat → Rat
  | 0 => 2
  | k+1 => (2*(k+1):Nat)/(2*(k+1)+1:Rat)*beta0 k
def beta (k : Nat) : Nat → Rat
  | 0 => beta0 k
  | n+1 => (2*n+1:Nat)/(2*n+2*k+3:Rat)*beta k n
theorem external_tide : -beta 10 2/12= -(131072/557732175:Rat) := by decide +kernel
theorem news_energy :
    (beta 18 0-114*beta 18 1+3801*beta 18 2-31464*beta 18 3+
     76176*beta 18 4)/3630=mass := by decide +kernel
#print axioms constraint_moments
#print axioms constraint_mass
#print axioms news_energy
end LQG.Continuum.ReggeBrillRadiation
