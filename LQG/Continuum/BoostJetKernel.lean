import LQG.SpinFoam.MagneticBeta
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.RealDeriv
/-! Compact angular presentation of one noncompact principal-series boost.
Symmetric frames use r = R/2. ρ is the doubled principal-series label:
the chart log phase coefficient is ρ/2, as in Han 2612.40411. -/
noncomputable section
open Real Set Complex
open scoped Topology
namespace LQG.Continuum.BoostJet
abbrev Polar:=Set.Icc (-1:ℝ) 1
def A (r:ℝ) (u:Polar):ℝ:=Real.cosh r+u.val*Real.sinh r
def B (r:ℝ) (u:Polar):ℝ:=Real.sinh r+u.val*Real.cosh r
theorem apos (r:ℝ) (u:Polar):0<A r u:=by
  have hu:|u.val|≤1:=abs_le.mpr u.property
  have h:|u.val*Real.sinh r|≤|Real.sinh r|:=by rw [abs_mul];simpa using mul_le_mul_of_nonneg_right hu (abs_nonneg (Real.sinh r))
  dsimp [A];linarith [Real.abs_sinh_lt_cosh r,neg_abs_le (u.val*Real.sinh r)]
def H (r:ℝ) (u:Polar):ℝ:=B r u/A r u
def H2 (r:ℝ) (u:Polar):ℝ:=1-(H r u)^2
theorem dA (r:ℝ) (u:Polar):HasDerivAt (A · u) (B r u) r:=(Real.hasDerivAt_cosh r).add ((Real.hasDerivAt_sinh r).const_mul _)
theorem dB (r:ℝ) (u:Polar):HasDerivAt (B · u) (A r u) r:=(Real.hasDerivAt_sinh r).add ((Real.hasDerivAt_cosh r).const_mul _)
theorem dH (r:ℝ) (u:Polar):HasDerivAt (H · u) (H2 r u) r:=by
  convert (dB r u).div (dA r u) (apos r u).ne' using 1 <;> first | rfl | (unfold H2 H;field_simp [(apos r u).ne'] <;> ring)

def alpha (n:ℕ) (rho:ℝ):ℂ:=-((n:ℂ)+2)/2+(rho:ℂ)*I/2
def E (n:ℕ) (rho r:ℝ) (u:Polar):ℂ:=alpha n rho*(Real.log (A r u):ℂ)+alpha n (-rho)*(Real.log (A (-r) u):ℂ)
def D (n:ℕ) (rho r:ℝ) (u:Polar):ℂ:=alpha n rho*(H r u:ℂ)-alpha n (-rho)*(H (-r) u:ℂ)
def T (n:ℕ) (rho r:ℝ) (u:Polar):ℂ:=alpha n rho*(H2 r u:ℂ)+alpha n (-rho)*(H2 (-r) u:ℂ)
def K (n:ℕ) (rho r:ℝ) (u:Polar):ℂ:=Complex.exp (E n rho r u)
def K1 (n:ℕ) (rho r:ℝ) (u:Polar):ℂ:=D n rho r u*K n rho r u
def K2 (n:ℕ) (rho r:ℝ) (u:Polar):ℂ:=(T n rho r u+(D n rho r u)^2)*K n rho r u
theorem dE (n:ℕ) (rho r:ℝ) (u:Polar):HasDerivAt (E n rho · u) (D n rho r u) r:=by
  have p (s:ℝ):HasDerivAt (fun a:ℝ=>(Real.log (A a u):ℂ)) (H s u:ℂ) s:=((dA s u).log (apos s u).ne').ofReal_comp
  convert ((p r).const_mul (alpha n rho)).add (((p (-r)).scomp r (hasDerivAt_neg r)).const_mul (alpha n (-rho))) using 1 <;> first | rfl | (unfold D;simp <;> ring)
theorem dD (n:ℕ) (rho r:ℝ) (u:Polar):HasDerivAt (D n rho · u) (T n rho r u) r:=by
  have p (s:ℝ):HasDerivAt (fun a:ℝ=>(H a u:ℂ)) (H2 s u:ℂ) s:=(dH s u).ofReal_comp
  convert ((p r).const_mul (alpha n rho)).sub (((p (-r)).scomp r (hasDerivAt_neg r)).const_mul (alpha n (-rho))) using 1 <;> first | rfl | (unfold T;simp <;> ring)
theorem dK (n:ℕ) (rho r:ℝ) (u:Polar):HasDerivAt (K n rho · u) (K1 n rho r u) r:=by
  convert (dE n rho r u).cexp using 1 <;> first | rfl | (unfold K1 K;ring)
theorem dK1 (n:ℕ) (rho r:ℝ) (u:Polar):HasDerivAt (K1 n rho · u) (K2 n rho r u) r:=by
  convert (dD n rho r u).mul (dK n rho r u) using 1 <;> first | rfl | (unfold K1 K2;ring)
@[simp] theorem zero_K (n:ℕ) (rho:ℝ) (u:Polar):K n rho 0 u=1:=by simp [K,E,A]
@[simp] theorem zero_K1 (n:ℕ) (rho:ℝ) (u:Polar):K1 n rho 0 u=(rho:ℂ)*I*(u.val:ℂ):=by
  simp [K1,D,H,B,A,alpha];ring
@[simp] theorem zero_K2 (n:ℕ) (rho:ℝ) (u:Polar):
    K2 n rho 0 u= -((n:ℂ)+2)+((n:ℂ)+2-(rho:ℂ)^2)*(u.val:ℂ)^2:=by
  simp [K2,T,D,H2,H,B,A,alpha];ring_nf;simp [Complex.I_sq];ring
#print axioms dK1
#print axioms zero_K2
end LQG.Continuum.BoostJet
