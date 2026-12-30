import Std

/-! # Projective readout from original volume labels |ν|=4 and 8
On the actual b chart its log-γ velocity equals −sin(2b)/2. Thus the two
neighboring Haar primitives are related before performing any spectral
integral. For the first pair this differentiates the single-residue answer
in γ and supplies the complementary (cos,sin) quadrature. These conclusions
are invariant under a common nonzero complex spectral calibration: the
source depends on absolute calibration only for interpreting single weights.
Stock checked here are the transfer, reconstruction, determinant, and the
telescoping flux for any finite block of arbitrary harmonic readouts. -/
namespace LQG.Phenomenology.TRVolumeTwo
open Std Lean.Grind
variable {R:Type} [Field R]

/-- For r=γF on either fixed-x chart, P₁=−r/(1+r²).
The log-γ derivative has the opposite sign to P₂, not to the second
angular density; the latter is recovered by integration by parts. -/
theorem primitive_derivative {r H i:R}(h:H=1+r*r)(hi:H*i=1):
    -r*i + 2*r*r*r*i*i = -((-r*i)*((r*r-1)*i)):=by grind

/-- a,b are cosβ/D and sinβ tanh(wk)/D, x=sin(kℓ), y=cos(kℓ).
A common nonzero coefficient may multiply both measured outputs. -/
def axis (a b x y:R):R:=a*x+b*y
def normal (a b x y:R):R:=a*y-b*x
def first (scale a b x y:R):R:=scale*axis a b x y
/-- R₈/√2 ; λ=γ²/(1+γ²) and z=k/√(1+γ²)>0. -/
def second (scale lam z a b x y:R):R:=
  scale*(lam*axis a b x y+z*normal a b x y)

theorem orthogonal_squares {a b x y:R}(unit:x*x+y*y=1):
    axis a b x y*axis a b x y + normal a b x y*normal a b x y=a*a+b*b:=by
  unfold axis normal;grind

theorem readout_ellipse {m lam z a b x y:R}(phase:x*x+y*y=1)(pol:a*a+b*b=1):
    let r:=first m a b x y
    let u:=second m lam z a b x y-lam*r
    z*z*r*r+u*u=z*z*m*m:=by
  dsimp only
  have h:=orthogonal_squares (a:=a) (b:=b) phase
  unfold first second;grind

/-- No single physical positive frequency (z ≠ 0) is dark in both sites;
 validity does not require normalizing either coordinate functional. -/
theorem dark_has_bright_neighbor {m lam z a b x y:R}(phase:x*x+y*y=1)
    (pol:a*a+b*b=1)(scale:m≠0)(freq:z≠0)(h:first m a b x y=0):
    second m lam z a b x y≠0:=by
  have t:=readout_ellipse (m:=m) (lam:=lam) (z:=z) phase pol
  dsimp only at t;intro j;grind

/-- Projective tomography, with no division by either output. This covers
vertical β, either vanishing site, and an unknown common calibration. -/
theorem recover_both {m lam z a b x y:R}(phase:x*x+y*y=1):
    let r:=first m a b x y
    let u:=second m lam z a b x y-lam*r
    z*r*x+u*y=z*m*a ∧ z*r*y-u*x=z*m*b:=by
  dsimp only;unfold first second axis normal;constructor <;> grind

/-- Distinct extension rays cannot produce the same coherent two-site ray
(nonzero t maps the projective pair (cosβ,sinβ) invertibly to (a,b)). -/
theorem projective_determinant {m n lam z a b c d x y:R}(phase:x*x+y*y=1):
    first m a b x y*second n lam z c d x y-
        second m lam z a b x y*first n c d x y=
          -(m*n*z)*(a*d-b*c):=by
  unfold first second axis normal;grind

/-- Real part of conjugate(u)v, so the boundary flux also applies to
complex superpositions in the real 2-component representation. -/
def overlap (u v:R×R):R:=u.1*v.1+u.2*v.2

theorem overlap_symm(a b:R×R):overlap a b=overlap b a:=by unfold overlap;grind

/-- Local squared-amplitude balance under log-γ variation of any finite
volume detector. hL,hR are the actual √[n(n±1)] transfer coefficients;
it telescopes without imposing a zero-flux boundary. -/
theorem site_flux {u L H du:R×R}{hL hR:R}
    (u1:2*du.1=hL*L.1-hR*H.1)(u2:2*du.2=hL*L.2-hR*H.2):
    2*overlap u du=hL*overlap L u-hR*overlap u H:=by unfold overlap;grind

def sumFirst (F:Nat→R):Nat→R
| 0=>0
| n+1=>sumFirst F n+F n

theorem finite_detector_flux (J flux:Nat→R)(localBalance:∀n,J n=flux n-flux (n+1))
    (N:Nat):sumFirst J N=flux 0-flux N:=by
  induction N with
  | zero=>simp [sumFirst];grind
  | succ n ih=>rw [sumFirst,ih,localBalance];grind

end LQG.Phenomenology.TRVolumeTwo
#print axioms LQG.Phenomenology.TRVolumeTwo.primitive_derivative
#print axioms LQG.Phenomenology.TRVolumeTwo.dark_has_bright_neighbor
#print axioms LQG.Phenomenology.TRVolumeTwo.projective_determinant
#print axioms LQG.Phenomenology.TRVolumeTwo.finite_detector_flux
