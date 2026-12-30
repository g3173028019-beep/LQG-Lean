import LQG.Continuum.IntrinsicLambdaNariaiCartanLoop

/-! Physical ordinary (Lambda=0) Schwarzschild Lorentz holonomy around
a 64-spacetime-geodesic-rod polygon at areal radius 8M/3. The one-
dimensional endpoint integral is enclosed, not replaced by its arc. -/
namespace LQG.Continuum.EPRLSchwarzschildPolygon
open LQG.Continuum.IntrinsicLambdaNariaiCartanLoop

def piL : Rat := 3141592653/10^9
def piU : Rat := 3141592654/10^9
def betaL : Rat := 2453627/10^8
def betaU : Rat := 2453632/10^8
def integralL (b : Rat) := 2*b+b^3*(1-b^2/6)^2
def integralU (b : Rat) := 2*b+b^3/(1-b^2/2)+(18/5:Rat)*b^5/(1-b^2/2)^2
def deficitL := piL-128*betaU
def deficitU := piU-128*betaL

theorem exact_machin_bounds :
  piL < 16*atanPartial (1/5) 8-4*atanPartial (1/239) 3 ∧
  16*atanPartial (1/5) 7-4*atanPartial (1/239) 2 < piU := by decide +kernel

theorem uniform_shell_lapse_sq :
  (8/3:Rat)*(1-4/64)=5/2 ∧ 1-2/(5/2:Rat)=1/5 ∧
  1-2/(8/3:Rat)=1/4 ∧ 1-2/(3:Rat)=1/3 ∧
  (5/6:Rat)^2<4/5 ∧ (4/3:Rat)<(7/6:Rat)^2 := by decide +kernel

theorem reciprocal_root_domain :
  0<betaL ∧ betaL<betaU ∧ betaU<1/40 ∧
  (3*(1/40:Rat)^2/(2*(1-(1/40:Rat)^2/2))) < 1/1000 := by decide +kernel

theorem actual_64_chord_integral_bracket :
  integralU betaL<piL/64 ∧ piU/64<integralL betaU ∧
  0<deficitL ∧ deficitL<deficitU ∧ deficitU<1/1000 := by decide +kernel

theorem actual_64_spacetime_geodesic_loop :
  (88/10^8:Rat) < deficitL^2-deficitL^4/12 ∧
  deficitU^2 < (91/10^8:Rat) := by decide +kernel

theorem integration_coefficients :
  (3/2:Rat)*(1-1/3)=1 ∧
  3*(3/2:Rat)^2*(1-2/3+1/5)=18/5 ∧
  (3/4:Rat)/6=1/8 ∧ (1/8:Rat)^2=1/64 := by decide +kernel

theorem small_angle_tail_identity (x : Rat) :
  (2+x+3*x^2)^2*(1-x)-4 =
  x^2*(9-7*x+3*x^2-9*x^3) := by grind

#print axioms actual_64_chord_integral_bracket
#print axioms actual_64_spacetime_geodesic_loop
end LQG.Continuum.EPRLSchwarzschildPolygon
