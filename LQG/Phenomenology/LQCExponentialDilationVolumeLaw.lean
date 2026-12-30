import Std.Tactic

/-! Coarse true-lattice volume readout of the global shallow-clock
dilation modes. The ratio is logarithmic volume/scalar time and
the current normalization is inherited from the original KG form. -/
namespace LQG.Phenomenology.ExponentialDilationVolumeLaw
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Splitting the cosine integral at b=1/n produces exactly the
field at the split; this algebra records the needed signed errors
from either side and avoids a pointwise large-n spectral guess. -/
theorem inverse_sine_split (I I0 I1 field E0 : R)
    (hI : I=I0+I1) (he : E0=I0-field) :
    I-field=E0+I1 := by grind

/-- The half-clock-real and half-clock-imaginary fields have a signed
physical current. For the complex wave this is Im(f̄ f'), not |f'|². -/
theorem signed_flux_coordinates (fR fI fpR fpI α β : R)
    (ha : α=fR*fpI) (hb : β=fI*fpR) :
    α-β=fR*fpI-fI*fpR := by grind

private theorem polar_expansion (C S M Mx θx r μ : R) :
    (M*C)*(-μ*(M*C)+r*(Mx*S+M*C*θx))-
      (M*S)*(μ*(M*S)+r*(Mx*C-M*S*θx)) =
    M^2*(C^2+S^2)*(-μ+r*θx) := by grind

private theorem radial_phase_weight (r M μ θx : R)
    (phase : (1-r^2)*θx= -μ*r) :
    (1-r^2)*(M^2*1*(-μ+r*θx))= -μ*M^2 := by
  have aux := congrArg (fun t => r*M^2*t) phase
  grind

/-- Common phase and envelope give the rapidity-density Jacobian;
the two real quadratures are both required at a volume. -/
theorem radial_current_from_quadratures
    (C S M Mx θx r μ xr xi yr yi : R) (unit : C^2+S^2=1)
    (hr : xr=M*C) (hi : xi=M*S)
    (vr : yr=μ*xi+r*(Mx*C-M*S*θx))
    (vi : yi= -μ*xr+r*(Mx*S+M*C*θx))
    (phase : (1-r^2)*θx= -μ*r) :
    (1-r^2)*(xr*yi-xi*yr)= -μ*M^2 := by
  rw [vi,vr,hr,hi,polar_expansion,unit]
  exact radial_phase_weight r M μ θx phase

/-- In the normalized positive flux, boost rapidity rather than
the bare speed is the measure. The median of r=tanh(s) at the
midpoint s=η/2 solves ρ(1+r²)=2r. -/
theorem median_doubling (C S r ρ : R) (h : C^2-S^2=1)
    (hr : r*C=S) (hρ : ρ*(C^2+S^2)=2*S*C) :
    C^2*(ρ*(1+r^2)-2*r)=0 := by grind

/-- For λ_s=1 we have ρ=1/√6. Its median exponent is exactly
√6−√5 (the smaller root), not one half of the endpoint exponent. -/
theorem illustrated_median (s6 s5 : R) (h6 : s6^2=6) (h5 : s5^2=5) :
    (s6-s5)*(s6+s5)=1 ∧ (s6-s5)^2+1=2*s6*(s6-s5) := by grind

end LQG.Phenomenology.ExponentialDilationVolumeLaw
