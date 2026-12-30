import LQG.Phenomenology.SolvableClockGeneratorFar

/-! # Exact matching of the odd clock amplitude to its moving volume front
The omitted terms are three explicit compact-clock errors, not an unknown
asymptotic ansatz for the large-volume eigenvectors. -/
namespace LQG.Phenomenology.ClockReturn.Front
open LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.ClockReturn.Poisson LQG.Phenomenology.ClockReturn.Site
open Real Filter Set MeasureTheory
noncomputable section

theorem far_split (m:ℕ){s U:ℝ}(hs:0≤s)(hU:s<U):
    let f:=responseSite m
    IntegrableOn (secondDiff f s) (Ioi U) ∧
    (∫u in Ioi U,secondDiff f s u)=2*f s/U+
       (∫t in Ioc (U-s) (U+s),sheet m (-s) t)-
       4*s*(∫t in Ioi (U+s),f t*resolventTail s t):=by
  dsimp only
  have U0:0<U:=hs.trans_lt hU
  let f:=responseSite m
  let A(u:ℝ):=2*f s*(u^2)⁻¹
  let B(u:ℝ):=f (u+s)/u^2
  let D(u:ℝ):=f (u+(-s))/u^2
  have E:secondDiff f s=fun u=>A u-B u+D u:=by
    funext u;unfold secondDiff A B D f
    rw [show s-u= -(u+(-s)) by ring,impulse_odd,add_comm s u];ring
  have ai:IntegrableOn A (Ioi U):=(square_int U0).const_mul _
  have bi:IntegrableOn B (Ioi U):=impulse_div_int m s U0
  have di:IntegrableOn D (Ioi U):=impulse_div_int m (-s) U0
  change IntegrableOn (secondDiff f s) _ ∧ _
  constructor
  · rw [E];exact (ai.sub bi).add di
  · have asmbl: (∫u in Ioi U,secondDiff f s u)=
        2*f s/U-(∫t in Ioi (U+s),sheet m s t)+(∫t in Ioi (U-s),sheet m (-s) t):=by
      rw [E]
      change (∫u in Ioi U,(A-B) u+D u)=_
      rw [integral_add (ai.sub bi) di]
      change (∫u in Ioi U,A u-B u)+(∫u in Ioi U,D u)=_
      rw [integral_sub ai bi]
      rw [show (∫u in Ioi U,A u)=2*f s/U by unfold A;rw [integral_const_mul,square_mass U0];ring,
          show (∫u in Ioi U,B u)=_ from (translate_sheet m s U0).2,
          show (∫u in Ioi U,D u)=_ from (translate_sheet m (-s) U0).2,sub_eq_add_neg U s]
    have Bl:IntegrableOn (sheet m s) (Ioi (U+s)):=(translate_sheet m s U0).1
    have Dl:IntegrableOn (sheet m (-s)) (Ioi (U-s)):=(translate_sheet m (-s) U0).1
    have hu':U-s≤U+s:=by linarith
    have Dr:=Dl.mono_set (Ioi_subset_Ioi hu')
    have diff:(∫t in Ioi (U+s),sheet m (-s) t)-(∫t in Ioi (U+s),sheet m s t)=
       -(4*s)*(∫t in Ioi (U+s),f t*resolventTail s t):=by
      rw [←integral_sub Dr Bl,←integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi;intro t ht
      change responseSite m t/(t-(-s))^2-responseSite m t/(t-s)^2= -(4*s)*(responseSite m t*(t/(t^2-s^2)^2))
      change U+s<t at ht
      have hn:t-s≠0:=by linarith
      have hp:t+s≠0:=by linarith
      rw [sub_neg_eq_add,show t^2-s^2=(t-s)*(t+s) by ring];field_simp [hn,hp] <;> ring
    rw [asmbl,split_interval hu' Dl];linarith only [diff]

def windowError (n:ℕ)(s U:ℝ):ℝ:=
    (∫u in Ioc (0:ℝ) U,secondDiff (responseSite (n+1)) s u)+
    2*responseSite (n+1) s/U+(∫t in Ioc (U-s) (U+s),sheet (n+1) (-s) t)

theorem match_amplitude (n:ℕ){s U:ℝ}(hs:0≤s)(hU:s<U):
    π*(transition 0 (n+1) s).im=windowError n s U-
       4*s*(∫t in Ioi (U+s),responseSite (n+1) t*resolventTail s t):=by
  have fi:=far_split (n+1) hs hU
  have hp:=hs.trans_lt hU
  have near:IntegrableOn (secondDiff (responseSite (n+1)) s) (Ioc 0 U):=by
    have hm:=impulse_cont (n+1)
    refine (integrableOn_const (C:=2*(16*(budget n)^4*(rapid (s+U))^n)) (μ:=volume) (s:=Ioc 0 U) (by finiteness)).mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable;unfold secondDiff;fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu;rw [Real.norm_eq_abs];exact near_point _ hs hp hu
  have hi:IntegrableOn (secondDiff (responseSite (n+1)) s) (Ioi 0):=by rw [←Ioc_union_Ioi_eq_Ioi hp.le];exact near.union fi.1
  have h0:(schKernel (statePoly (n+1)) s).im=(transition 0 (n+1) s).im:=by
    rw [connect_wave];unfold transition detector;simp [show statePoly 0=1 by rfl]
  rw [←h0,←absolute_generator]
  change (∫u in Ioi 0,secondDiff (responseSite (n+1)) s u)=_
  rw [split_interval hp.le hi,fi.2];unfold windowError;ring

end
end LQG.Phenomenology.ClockReturn.Front
#print axioms LQG.Phenomenology.ClockReturn.Front.match_amplitude
