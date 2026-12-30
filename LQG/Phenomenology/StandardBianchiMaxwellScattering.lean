import Std

/-! Finite exact polynomial witnesses for the axis Maxwell physical
scattering on the standard improved Bianchi-I LQC massless-scalar bounce.
The full analytic effective solution and Jost proof are in the paired note.
No statement of photon occupation is inferred from these algebra leaves alone. -/
namespace LQG.Phenomenology.StandardBianchiMaxwellScattering
open Std Lean.Grind

-- Trigonometric pair sum after the mean/relative-phase decomposition.
-- C,D are sums of the offset cosine/sine; A is the pair-difference cosine sum.
theorem offset_pair_norm (c1 c2 c3 s1 s2 s3 : Rat)
    (h1:c1*c1+s1*s1=1) (h2:c2*c2+s2*s2=1) (h3:c3*c3+s3*s3=1) :
    (c1+c2+c3)^2+(s1+s2+s3)^2 =
      3+2*(c1*c2+s1*s2+c1*c3+s1*s3+c2*c3+s2*s3) := by grind

theorem volume_squared_factor (R A K y X : Rat) (hc:R*X=A-2*K*y*y) :
    R*R*(1-X*X) = (R-A+2*K*y*y)*(R+A-2*K*y*y) := by grind

-- Exact quadratic-phase Taylor coefficients of the directional triad rates.
theorem directional_linear (s c qi qj qk : Rat) (h:qi+qj+qk=0) :
    c*c*(qj+qk)-2*s*s*qi= -(c*c+2*s*s)*qi := by grind

theorem directional_quadratic (s c qi qj qk : Rat) (h:qi+qj+qk=0) :
    -s*c*(qj*qj+qk*qk)/2-s*c*qi*(qj+qk)-s*c*qi*qi=
      s*c*(qi*qi-(qi*qi+qj*qj+qk*qk))/2 := by grind

theorem directional_tracefree_second (s c qi qj qk : Rat) :
    s*c*(qi*qi-(qi*qi+qj*qj+qk*qk))/2 -
      (s*c*(qi*qi-(qi*qi+qj*qj+qk*qk))/2+
       s*c*(qj*qj-(qi*qi+qj*qj+qk*qk))/2+
       s*c*(qk*qk-(qi*qi+qj*qj+qk*qk))/2)/3 =
      s*c*(qi*qi-(qi*qi+qj*qj+qk*qk)/3)/2 := by grind

-- f=e^h A, w=h'. Original mode A''+2w A'+k² A=0.
theorem physical_canonical_rescale (Z A Ap App w wp k : Rat) :
    Z*(App+2*w*Ap+(w*w+wp)*A)+(k*k-w*w-wp)*Z*A=
      Z*(App+2*w*Ap+k*k*A) := by grind

-- A=∂−w intertwines the two transverse polarizations.
theorem partner_first_derivative (f fp w wp k : Rat) :
    (w*w+wp-k*k)*f-wp*f-w*fp=(w*w-k*k)*f-w*fp := by grind

theorem physical_partner_intertwiner (f fp w wp wpp k : Rat) :
    (2*w*wp+wpp)*f+(w*w+wp-k*k)*fp-wpp*f-2*wp*fp-
      w*(w*w+wp-k*k)*f =
      (w*w-wp-k*k)*(fp-w*f) := by grind

theorem partner_wronskian (f fp g gp w k : Rat) :
    (fp-w*f)*((w*w-k*k)*g-w*gp)-
      ((w*w-k*k)*f-w*fp)*(gp-w*g) =
      k*k*(f*gp-fp*g) := by grind

-- The Jost normalization i/k multiplies ∂ on e^{-ikτ} by +1,
-- and on e^{+ikτ} by −1; using real/imaginary pairs without divisions.
theorem incoming_free_phase (a b k ki : Rat) (h:k*ki=1) :
    (-ki*(-k*a),ki*(k*b))=(a,b) := by
  congr <;> grind

theorem outgoing_negative_phase (a b k ki : Rat) (h:k*ki=1) :
    (-ki*(k*a),ki*(-k*b))=(-a,-b) := by
  congr <;> grind

theorem equal_actual_occupations (br bi : Rat) :
    (-br)^2+(-bi)^2=br^2+bi^2 := by grind

theorem equal_flux_normalization (ar ai br bi : Rat) :
    ar^2+ai^2-((-br)^2+(-bi)^2)=ar^2+ai^2-(br^2+bi^2) := by grind

-- Polarization production first variation of the partner potentials.
theorem partner_difference (w wp : Rat) :
    (w*w+wp)-(w*w-wp)=2*wp := by grind

end LQG.Phenomenology.StandardBianchiMaxwellScattering
#print axioms LQG.Phenomenology.StandardBianchiMaxwellScattering.volume_squared_factor
#print axioms LQG.Phenomenology.StandardBianchiMaxwellScattering.physical_partner_intertwiner
#print axioms LQG.Phenomenology.StandardBianchiMaxwellScattering.partner_wronskian
