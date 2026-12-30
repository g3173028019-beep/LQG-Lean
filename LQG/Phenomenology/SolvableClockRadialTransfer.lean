import LQG.Phenomenology.SolvableClockFilteredWave

/-! # Exact physical radial recurrence with no spectral ansatz for later sites
The Jacobi momentum operator forces every outward impulse response from
the first volume once the first retarded row is known. This does not
require uniqueness for an unconstrained infinite vector-valued PDE. -/
namespace LQG.Phenomenology.ClockReturn.Quadrature
open LQG.Phenomenology.ClockReturn.Site Real Complex Filter Set MeasureTheory Polynomial
open scoped Topology
noncomputable section

def responseSite (n:ℕ):ℝ→ℝ:=sineMode (statePoly n)
def dd (f:ℝ→ℝ):ℝ→ℝ:=deriv (deriv f)

theorem wave_sub (p q:ℝ[X])(s:ℝ):sineMode (p-q) s=sineMode p s-sineMode q s:=by
  suffices waveKernel (p-q) s=waveKernel p s-waveKernel q s by unfold sineMode;rw [this,Complex.sub_im]
  unfold waveKernel;rw [←integral_sub (wave_int p s) (wave_int q s)];apply integral_congr_ae;apply Eventually.of_forall;intro k
  simp only [lineW,modal,eval_sub,ofReal_sub,sub_mul]

theorem sine_scale (a:ℝ)(p:ℝ[X])(s:ℝ):sineMode (C a*p) s=a*sineMode p s:=by
  unfold sineMode;rw [wave_scale];simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]

theorem radial_origin (s:ℝ):responseSite 0 s=sineProfile s:=by
  rw [←exact_sine_propagator];unfold responseSite statePoly sineMode waveKernel kgResponse
  simp only [lineW,modal,eval_one,ofReal_one,one_mul]

theorem radial_first (s:ℝ):off 0*responseSite 1 s=dd (responseSite 0) s+diag 0*responseSite 0 s:=by
  have h: statePoly 1=C (off 0)⁻¹*((C (diag 0))*statePoly 0-X*statePoly 0):=by rw [show statePoly 0=1 by rfl,mul_one,mul_one];rfl
  unfold dd responseSite;rw [h,sine_scale,wave_sub,sine_scale,sine_equation];field_simp [(off_pos 0).ne'];ring

theorem radial_next (n:ℕ)(s:ℝ):off (n+1)*responseSite (n+2) s=
    dd (responseSite (n+1)) s+diag (n+1)*responseSite (n+1) s-off n*responseSite n s:=by
  have h:statePoly (n+2)=C (off (n+1))⁻¹*((C (diag (n+1))*statePoly (n+1)-X*statePoly (n+1))-C (off n)*statePoly n):=by
    rw [←sub_mul];rfl
  unfold dd responseSite;rw [h,sine_scale,wave_sub,wave_sub,sine_scale,sine_scale,sine_equation]
  field_simp [(off_pos (n+1)).ne'];ring

end
end LQG.Phenomenology.ClockReturn.Quadrature
#print axioms LQG.Phenomenology.ClockReturn.Quadrature.radial_origin
#print axioms LQG.Phenomenology.ClockReturn.Quadrature.radial_next
