import Std
/-! Exact spectral ingredients of a uniform-duration first-volume POVM.
The two input spectra are those of the *normalized volume coordinates*:
4 k cos²(ell k)/sinh(pi k) and 4 k sin²(ell k)/sinh(pi k) at gamma=1.
Squared density, not the square of total mass, determines how many modes
participate. Full Plancherel/trace-class passage is analytical. -/
namespace LQG.Phenomenology.TRDurationDetector
open Std Lean.Grind
variable {R:Type} [Field R]

theorem four_harmonics (s c:R) (circle:s*s+c*c=1):
    let d:=c*c-s*s
    let e:=2*d*d-1
    8*c*c*c*c=3+4*d+e ∧ 8*s*s*s*s=3-4*d+e:=by
  dsimp only;constructor <;> grind

/-- Scaled transform moments j_i=π I(i ell) and h=ell/√2.
Density square integrals are exactly two times [3j0 ±4j2 +j4]/π.
All normalizations survive these two linear equations. -/
theorem selected_square_density (j0 j2 j4 h:R)
    (zero:6*j0=1)(middle:2*j2=2*h-1)(last:16*j4=3*h-1):
    8*(2*(3*j0+4*j2+j4))=67*h-25 ∧
    8*(2*(3*j0-4*j2+j4))=39-61*h:=by
  constructor <;> grind

/-- p=1/4,3/4 are true instantaneous projection norms at this site.
For the participation asymptote rate=p²/[2π∫ρ²]; V,H=8π∫ρ². -/
theorem participation_rates (V H pv ph rv rh:R)
    (v:4*pv=3)(h:4*ph=1)
    (ratev:V*rv=4*pv*pv)(rateh:H*rh=4*ph*ph):
    4*V*rv=9 ∧ 4*H*rh=1:=by constructor <;> grind

/-- Full spectral density of a finite set D is the sum of the row squares;
squaring W produces all ordered cross terms in the two-time trace, not
just individual self-correlation intensities. -/
theorem adjacent_trace_terms (u v:R):
    (u+v)*(u+v)-u*u-v*v=2*u*v:=by grind

end LQG.Phenomenology.TRDurationDetector
#print axioms LQG.Phenomenology.TRDurationDetector.four_harmonics
#print axioms LQG.Phenomenology.TRDurationDetector.selected_square_density
#print axioms LQG.Phenomenology.TRDurationDetector.participation_rates
