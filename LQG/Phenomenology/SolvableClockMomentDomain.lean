import LQG.Phenomenology.SolvableClockPhysicalResolution
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Loss of every strictly positive volume moment under the one-frequency clock
Given Craig's genuine L² resolution (not a pointwise convergence input),
a nonzero finite-volume preparation cannot retain *any* positive volume
moment after a nonzero massless-scalar clock interval. This is a domain
effect, not loss of Hilbert norm, and does not apply to the real sine or
cosine filtered states. See also Kamiński, arXiv:1906.07554. -/
namespace LQG.Phenomenology.ClockReturn.Dirichlet
open LQG.Phenomenology.ClockReturn.Site Complex Metric Set Filter Polynomial
open scoped Topology Polynomial
noncomputable section

def evolvedPacket (s:ℝ)(p:ℂ[X])(z:ℂ):ℂ:=Complex.exp (I*s*z)*p.eval (z^2)

private theorem shell_analytic (p:ℂ[X]):AnalyticOnNhd ℂ (fun z:ℂ=>p.eval (z^2)) univ:=
  (p.differentiable.comp (differentiable_id.pow 2)).differentiableOn.analyticOnNhd isOpen_univ

private theorem entire (s:ℝ)(p:ℂ[X]):AnalyticOnNhd ℂ (evolvedPacket s p) univ:=by
  intro z _
  apply AnalyticAt.mul
  · fun_prop
  · exact shell_analytic p z (mem_univ _)

private theorem imaginary_zero {s r:ℝ}{p:ℂ[X]}(hs:s≠0)
    (h:∀z∈ball (0:ℂ) r,evolvedPacket s p (-z)=evolvedPacket s p z){t:ℝ}(ht:0<t)(htr:t<r):
    p.eval ((I*(t:ℂ))^2)=0:=by
  let z:=I*(t:ℂ)
  have hz:z∈ball 0 r:=by rw [mem_ball_zero_iff];unfold z;rw [norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs,abs_of_pos ht];exact htr
  have H:=h z hz
  have hneg:I*(s:ℂ)*(-z)=((s*t:ℝ):ℂ):=by unfold z;push_cast;calc _=-(I*I)*((s:ℂ)*(t:ℂ)):=by ring
                                                                   _=_:=by rw [I_mul_I];ring
  have hpos:I*(s:ℂ)*z=((-s*t:ℝ):ℂ):=by unfold z;push_cast;calc _=(I*I)*((s:ℂ)*(t:ℂ)):=by ring
                                                              _=_:=by rw [I_mul_I];ring
  unfold evolvedPacket at H;rw [hneg,hpos,neg_sq,←Complex.ofReal_exp,←Complex.ofReal_exp] at H
  have hn:(↑(Real.exp (s*t)):ℂ)≠(↑(Real.exp (-s*t)):ℂ):=by
    intro he;have he':=Real.exp_injective (Complex.ofReal_injective he)
    exact (mul_ne_zero hs ht.ne') (by linarith)
  exact (mul_eq_mul_right_iff.mp H).resolve_left hn

theorem no_positive_moment {s a:ℝ}{p:ℂ[X]}{c:ℕ→ℂ}(hs:s≠0)(ha:0<a)(hp:p≠0)
    (hr:SpectralResolution c (evolvedPacket s p)):¬FinMoment a c:=by
  intro hm
  have h:=continued_physical ha hm hr ((entire s p).mono (subset_univ _))
  have he (z:ℂ)(hz:z∈ball 0 (radius a)):evolvedPacket s p (-z)=evolvedPacket s p z:=by
    rw [←h hz,←h (show -z∈ball 0 (radius a) by simpa [mem_ball_zero_iff] using hz),spectral_even]
  have hq:AnalyticOnNhd ℂ (fun z:ℂ=>p.eval (z^2)) univ:=by
    intro z _;exact shell_analytic p z (mem_univ _)
  have hh:EqOn (fun z:ℂ=>p.eval (z^2)) 0 univ:=by
    apply hq.eqOn_zero_of_preconnected_of_mem_closure isPreconnected_univ (mem_univ (0:ℂ))
    apply Metric.mem_closure_iff.mpr;intro e he'
    let t:=min (radius a) e /2
    have hm':0<min (radius a) e:=lt_min (radius_facts ha).1 he'
    have ht:0<t:=by dsimp [t];positivity
    have htr:t<radius a:=by dsimp [t];linarith [min_le_left (radius a) e]
    have hte:t<e:=by dsimp [t];linarith [min_le_right (radius a) e]
    refine ⟨I*(t:ℂ),⟨imaginary_zero hs he ht htr,?_⟩,?_⟩
    · exact mul_ne_zero I_ne_zero (by exact_mod_cast ht.ne')
    · simpa [dist_zero_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] using hte
  apply hp;apply Polynomial.funext;intro w
  obtain ⟨z,hz⟩:=IsAlgClosed.exists_pow_nat_eq w (n:=2) (by decide)
  simpa only [hz,eval_zero,Pi.zero_apply] using hh (mem_univ z)

theorem first_volume_loss {s a:ℝ}(hs:s≠0)(ha:0<a)
    (hr:SpectralResolution (fun n=>transition 0 n s) (evolvedPacket s 1)):
    ¬Summable (fun n:ℕ=>((n:ℝ)+1)^a*‖transition 0 n s‖^2):=
  no_positive_moment hs ha one_ne_zero hr

end
end LQG.Phenomenology.ClockReturn.Dirichlet
#print axioms LQG.Phenomenology.ClockReturn.Dirichlet.no_positive_moment
#print axioms LQG.Phenomenology.ClockReturn.Dirichlet.first_volume_loss
