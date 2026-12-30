import Std

/-! Exact algebra for the original nonminimal EMG scalar wave,
its corrected Liouville transformation, source-potential mismatch,
and spectral/flux obstruction. Analytic operator proof in companion note. -/
namespace LQG.Phenomenology.EMGNonminimalQNMStability
open Std Lean.Grind

-- g=f sqrt(beta), and 2 g g_r=beta_r f^2+2 beta f f_r.
-- Multiplication by g avoids divisions in the physical derivative coefficient.
theorem tortoise_damping_half (g gr f fr beta br : Rat)
    (h : 2*g*gr=br*f*f+2*beta*f*fr) :
    2*(beta*f*fr-g*gr)= -br*f*f := by grind

theorem printed_damping_double (g gr f fr beta br : Rat)
    (h : 2*g*gr=br*f*f+2*beta*f*fr) :
    -br*f*f = 2*(beta*f*fr-g*gr) := by grind

-- u=Z S with Z'/Z=-zeta, so the zeroth-order correction has PLUS zeta'.
theorem liouville_derivative_sign (Z S Sp Spp z zp : Rat) :
    Z*(Spp-2*z*Sp+(z*z-zp)*S)+2*z*Z*(Sp-z*S)
      = Z*(Spp-(z*z+zp)*S) := by grind

theorem source_eq75_missing_term (x L : Rat) :
    (1-2*x)*(L+2*x)+3-20*x+30*x*x =
    3+L-2*x*L-18*x+26*x*x := by grind

theorem source_eq75_excess (x L : Rat) :
    (3+L-2*x*L+26*x*x)-
      ((1-2*x)*(L+2*x)+3-20*x+30*x*x)=18*x := by grind

theorem positive_factor_plus (d u z : Rat) :
    (d+z*u)^2=d*d+z*z*u*u+2*z*u*d := by grind

theorem positive_factor_minus (d u z : Rat) :
    (d-z*u)^2=d*d+z*z*u*u-2*z*u*d := by grind

theorem upper_plane_no_real_nonnegative_square
    (a b N E : Rat) (hb : b>0) (hn : N>0) (he : E≥0)
    (hi : 2*a*b*N=0) (hr : (a*a-b*b)*N=E) : False := by
  have hbN := OrderedRing.mul_pos hb hn
  have hbN2 := OrderedRing.mul_pos (show (0:Rat)<2 by decide +kernel) hbN
  have hneq : 2*(b*N) ≠ 0 := by grind
  have hz : a*(2*(b*N))=0 := by grind
  have ha : a=0 := by grind
  have hneg := OrderedRing.mul_pos hb hbN
  have hE : E = -(b*(b*N)) := by rw [ha] at hr; grind
  rw [hE] at he
  grind

theorem opposing_flux_identity (w P Q : Rat)
    (h : -w*P=w*Q) : w*(P+Q)=0 := by grind

theorem positive_flux_incompatible (w P Q : Rat)
    (hw : w≠0) (hp : P>0) (hq : Q>0)
    (h : -w*P=w*Q) : False := by
  have hz := opposing_flux_identity w P Q h
  have hpos : 0<P+Q := by grind
  have hn : P+Q≠0 := by grind
  grind

-- For real coefficients, conjugation exchanges omega with -conj(omega)
-- under the same radiation signs, not with -omega.
theorem conjugate_square_real (a b : Rat) :
    (-a)*(-a)-b*b=a*a-b*b := by grind

theorem conjugate_square_imag (a b : Rat) :
    2*(-a)*b= -(2*a*b) := by grind

end LQG.Phenomenology.EMGNonminimalQNMStability
#print axioms LQG.Phenomenology.EMGNonminimalQNMStability.liouville_derivative_sign
#print axioms LQG.Phenomenology.EMGNonminimalQNMStability.upper_plane_no_real_nonnegative_square
#print axioms LQG.Phenomenology.EMGNonminimalQNMStability.positive_flux_incompatible
