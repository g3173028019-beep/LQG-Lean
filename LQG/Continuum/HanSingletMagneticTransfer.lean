import Init.Grind
/-! Exact transfer-pole and Wick/normalization algebra for the original
center-even compressed plaquette in the ultraviolet microscopic limit. -/
namespace LQG.Continuum.HanSingletMagneticTransfer
open Lean Grind

/-- Massive one-dimensional lattice Green equation away from its source;
r is the decaying Fourier root for a given nonzero spatial momentum. -/
theorem time_transfer_step (r k : Rat) (p : r^2-(2+k)*r+1=0)
    (t : Nat) :
    r^(t+2)-(2+k)*r^(t+1)+r^t=0 := by
  have q:=congrArg (fun z : Rat => r^t*z) p
  simp only [Semiring.pow_succ] at *
  grind

/-- At the source the reciprocal of r^(-1)-r fixes the lattice
Green function normalization. We avoid division by using r*s=1. -/
theorem residue_at_zero (r s k g : Rat) (sum : r+s=2+k)
    (norm : g*(s-r)=1) : (2+k)*g-2*r*g=1 := by grind

/-- Three independent colors, each with Gaussian covariance c:
three diagonal Wick contractions, six independent off-diagonals. -/
theorem original_word_connected (u v c : Rat) :
   3*(u*v+2*c^2)+6*u*v-(3*u)*(3*v)=6*c^2 := by grind

theorem angular_factors :
    (1-(1/3):Rat)=2/3 ∧ (1-2*(1/3)+(1/5):Rat)=8/15 := by decide +kernel

theorem three_exact_coefficients :
    (6/64*4^2:Rat)=3/2 ∧
    (6/64*4*(8/15)/2*(24/32):Rat)=3/40 ∧
    (3/2/5040:Rat)=1/3360 := by decide +kernel

#print axioms time_transfer_step
#print axioms original_word_connected
end LQG.Continuum.HanSingletMagneticTransfer
