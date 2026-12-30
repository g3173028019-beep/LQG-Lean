import LQG.Phenomenology.SolvableClockFifthScale
import LQG.Phenomenology.SolvableClockVolumeCompleteness

/-! # A coherent three-clock preparation changes the large-volume Born law
For the true one-orientation U, not its real part, prepare
(U(T)−2I+U(−T))|1⟩. Its cubic logarithmic amplitude cancels at every
clock. On the next scale the out-of-phase amplitude equals −96 s T²/π.
The subtraction is on complex state vectors, not a mixture of histories. -/
namespace LQG.Phenomenology.ClockReturn.Front
open LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.DensityWeyl LQG.Phenomenology.DensityVolume LQG.Phenomenology.ClockReturn.Site LQG.Phenomenology.ClockReturn.Spectral LQG.Phenomenology.QuantumDensity
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

def compensated(s R:ℝ)(n:ℕ):ℝ:=fifthScale n*(π*(transition 0 n s).im+4*s*cubicFront n R)

theorem compensated_future {s R:ℝ}(hs:0≤s)(hR:2*s+1≤R):
    Tendsto (compensated s R) atTop (𝓝 (-16*s^3)):=by
  let U:=R-s
  have hu:s<U:=by unfold U;linarith
  have u1:1≤U:=by unfold U;linarith
  have eu:U+s=R:=by unfold U;ring
  have hr:0<R:=by linarith
  have E:=fifth_error hs hu u1
  have H:=(difference_front s hr (by rw [abs_of_nonneg hs];linarith)).comp (tendsto_add_atTop_nat 1)
  have T:=E.sub (H.const_mul (8*s));rw [show (0:ℝ)-8*s*(2*s^2)= -16*s^3 by ring] at T
  apply (tendsto_add_atTop_iff_nat 1).mp;apply T.congr;intro n
  have line:=match_amplitude n hs hu;rw [eu] at line
  unfold compensated;rw [line];dsimp only [Function.comp_apply,fifthScale];ring

theorem compensated_limit(s R:ℝ)(hR:2*|s|+1≤R):
    Tendsto (compensated s R) atTop (𝓝 (-16*s^3)):=by
  rcases le_total 0 s with hs|hs
  · rw [abs_of_nonneg hs] at hR;exact compensated_future hs hR
  · rw [abs_of_nonpos hs] at hR
    have H:=(compensated_future (s:=-s) (neg_nonneg.mpr hs) hR).neg
    rw [show -(-16*(-s)^3)= -16*s^3 by ring] at H
    apply H.congr;intro n;unfold compensated;rw [opposite_clock,Complex.conj_im];ring

def coherentDif(T s:ℝ)(n:ℕ):ℂ:=transition 0 n (s+T)-2*transition 0 n s+transition 0 n (s-T)

theorem coherent_imaginary(T s:ℝ):
    Tendsto (fun n=>fifthScale n*(coherentDif T s n).im) atTop (𝓝 (-96*s*T^2/π)):=by
  let R:=2*(|s|+|T|)+1
  have h1:2*|s+T|+1≤R:=by unfold R;linarith only [abs_add_le s T]
  have h2:2*|s|+1≤R:=by unfold R;linarith [abs_nonneg T]
  have h3:2*|s-T|+1≤R:=by unfold R;linarith only [abs_sub s T]
  have H:=(((compensated_limit _ _ h1).sub ((compensated_limit _ _ h2).const_mul 2)).add (compensated_limit _ _ h3)).div_const π
  rw [show (-16*(s+T)^3-2*(-16*s^3)+ -16*(s-T)^3)/π= -96*s*T^2/π by ring] at H
  apply H.congr;intro n;unfold coherentDif compensated
  rw [two_mul (transition 0 n s)];simp only [Complex.add_im,Complex.sub_im];field_simp [Real.pi_ne_zero] <;> ring

theorem coherent_real(T s:ℝ):Tendsto (fun n=>fifthScale n*(coherentDif T s n).re) atTop (𝓝 0):=by
  have H:=((fifth_real (s+T)).sub ((fifth_real s).const_mul 2)).add (fifth_real (s-T));simp only [mul_zero,sub_zero,add_zero] at H
  apply H.congr;intro n;unfold coherentDif;rw [two_mul (transition 0 n s)];simp only [Complex.add_re,Complex.sub_re];ring

def clockPulse(T:ℝ):Hilb:=concreteClock.evolve T (eye 0)-(2:ℂ) • eye 0+concreteClock.evolve (-T) (eye 0)

theorem pulse_coordinates(T s:ℝ)(n:ℕ):concreteClock.evolve s (clockPulse T) n=coherentDif T s n:=by
  rw [clockPulse,map_add,map_sub,map_smul,concrete_group,concrete_group]
  change concreteClock.evolve (s+T) (eye 0) n-2*concreteClock.evolve s (eye 0) n+concreteClock.evolve (s+ -T) (eye 0) n=_
  rw [concreteClock.matrix,concreteClock.matrix,concreteClock.matrix];rfl

theorem unnormalized_pulse_born(T s:ℝ):Tendsto (fun n:ℕ=>((n:ℝ)+1)*centerTime n^10*‖concreteClock.evolve s (clockPulse T) n‖^2) atTop (𝓝 (9216*s^2*T^4/π^2)):=by
  have H:=((coherent_real T s).pow 2).add ((coherent_imaginary T s).pow 2)
  rw [show (0:ℝ)^2+(-96*s*T^2/π)^2=9216*s^2*T^4/π^2 by ring] at H
  apply H.congr;intro n;rw [pulse_coordinates,Complex.sq_norm,Complex.normSq_apply,mul_pow,mul_pow,fifthScale,mul_pow,real_weight_square];ring

end
end LQG.Phenomenology.ClockReturn.Front
#print axioms LQG.Phenomenology.ClockReturn.Front.unnormalized_pulse_born
