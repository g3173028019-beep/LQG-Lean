import LQG.Continuum.HanLongClockLogPressure
/-! The boost-energy source lives on sites but need not separate its
two temporal slots.  Use the genuine positive TWO-clock moment, not
the more special old one-clock nuclear estimate. -/
namespace LQG.Continuum.PhysicalShell
open Lean.Grind Std LongClock
variable {R:Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
 [IsLinearOrder R] [OrderedRing R]
theorem two_clock {α:Type}(e:α→R)(rho:R)(n:Nat)(xs:List α)
 (h:∀i∈xs,0≤e i ∧ e i≤rho):
 total (fun i=>(e i^2)^(n+1)) xs≤(rho^2)^n*total (fun i=>e i^2) xs:=by
 apply spectral_peak;intro i hi
 have ⟨l,u⟩:=h i hi
 have p:0≤rho:=by grind
 have s:=OrderedRing.mul_nonneg l l
 have a:=OrderedRing.mul_le_mul_of_nonneg_right u l
 have b:=OrderedRing.mul_le_mul_of_nonneg_left u p
 constructor <;> grind
/-- To remove a global set from an actual signed pressure-compensated
ratio one needs bounds on BOTH true numerator and denominator, even
though their volumes differ by sixteen. -/
theorem input_errors {a b u:R}(aa:-u≤a)(ab:a≤u)(bb:-u≤b)(bc:b≤u):
 -(17*u)≤a-16*b ∧ a-16*b≤17*u:=by grind
/-- The three-color Gaussian star and angular chord sectors. -/
theorem widths : 7*3+3*3=2*15 ∧ 7*3=21 ∧ 3*3=9 :=by decide
#print axioms two_clock
#print axioms input_errors
end LQG.Continuum.PhysicalShell
