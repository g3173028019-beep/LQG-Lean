import Std
/-! Critical curvature/mesh double limit of the actual timelike
Gentle rectangular prisms at an LRS Kasner singularity. These are
the cleared Euler and true hinge-readout identities for the surviving
single-axis boost, not an effective isotropic Friedmann Ansatz. -/
namespace LQG.Continuum.KasnerLayer
open Lean.Grind Std
variable {R:Type} [CommRing R]
def denom (g:R):R:=9*g*(4*g-3)
def anum (_:R):R:=4
def bnum (g:R):R:=4*g-6
def gsecond (g:R):R:= -6*g^2*(g-1)
/-- First line: transverse Euler balance B+g A=2/(9g); second:
original fast Euler equation after taking the one-fast-slope limit. -/
theorem original_euler (g:R):
 9*g*(bnum g+g*anum g)=2*denom g ∧
 18*g*bnum g+12*gsecond g*anum g+(8*g-4)*denom g=0:=by
 simp only [denom,anum,bnum,gsecond];constructor <;> grind
/-- Nonzero second derivative of the true endpoint energy is the
criterion for forward positive lapse matching, not an imposed clock. -/
theorem true_time_hessian (g:R):
 8*g^2*(g-1)*(anum g)^2-4*g*anum g*bnum g-2*(bnum g)^2
 =8*(4*g*(g-1)+3)*(4*g-3):=by simp only [anum,bnum];grind
/-- Fast curvature has the atanh derivative g; the slow two have one.
The trace misses the vacuum value at every nonzero mesh ratio. -/
theorem tidal_trace (g:R):
 -(g*anum g+2*bnum g)= -12*(g-1):=by simp only [anum,bnum];grind
/-- A causal rational example n T^(4/3)=1/4. Evaluate the originals,
not only a formal residual at inaccessible Kasner slopes. -/
theorem physical_example :
 let p:Rat:= -1/4
 let u:Rat:=2/3
 let b:Rat:=2*p
 let g:Rat:=1/(1-b^2)
 let a:Rat:=anum g/denom g
 let d:Rat:=bnum g/denom g
 u^2+2*u*p*g=0 ∧ g=4/3 ∧ a=1/7 ∧ d= -1/42 ∧
 -(g*a+2*d)= -1/7 ∧ (p*u)= -1/6 ∧ u^2=4/9:=by decide +kernel
/-- In this same critical mesh the nominal continuum Kasner is itself
timelike, so its nonzero lapse defect is not explained by an acausal
choice of foreground data. -/
theorem continuum_data_rejected :
 let p:Rat:= -1/3
 let u:Rat:=2/3
 let b:Rat:=2*p
 b^2<1 ∧ u^2 + 2*u*p/(1-b^2)= -16/45 :=by decide +kernel
#print axioms original_euler
#print axioms true_time_hessian
#print axioms tidal_trace
#print axioms physical_example
#print axioms continuum_data_rejected
end LQG.Continuum.KasnerLayer
