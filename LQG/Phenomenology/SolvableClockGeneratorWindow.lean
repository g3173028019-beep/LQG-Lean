import LQG.Phenomenology.SolvableClockInnerWindow

/-! # The singular clock generator contributes exponentially little inside a fixed window
The two subtractions must remain together at zero. Two applications of the real
mean value inequality control the unsmoothed, actual positive-frequency kernel. -/
namespace LQG.Phenomenology.ClockReturn.Front
open LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.ClockReturn.Poisson
open Real Filter Set MeasureTheory
noncomputable section

private theorem second_bound {f g h:ℝ→ℝ}{s u U C:ℝ}
    (hf:∀t,HasDerivAt f (g t) t)(hg:∀t,HasDerivAt g (h t) t)
    (C0:0≤C)(hs:0≤s)(hu:0<u)(huU:u≤U)
    (Hb:∀t, |t|≤s+U→|h t|≤C):|secondDiff f s u|≤2*C:=by
  let D(v:ℝ):=2*f s-f (s+v)-f (s-v)
  have dD (v:ℝ): HasDerivAt D (g (s-v)-g (s+v)) v:=by
    have plus:HasDerivAt (fun w:ℝ=>s+w) 1 v:=by simpa using (hasDerivAt_id v).const_add s
    have minus:HasDerivAt (fun w:ℝ=>s-w) (-1) v:=by simpa using (hasDerivAt_id v).const_sub s
    apply (((hasDerivAt_const v (2*f s)).sub ((hf _).comp v plus)).sub ((hf _).comp v minus)).congr_deriv
    ring
  have hd(v:ℝ)(hv:v∈Ico 0 u):‖g (s-v)-g (s+v)‖≤2*C*u:=by
    have H:=norm_image_sub_le_of_norm_deriv_le_segment' (a:=s-v) (b:=s+v)
        (fun t _=>(hg t).hasDerivWithinAt) (C:=C) (fun t ht=>by
          rw [Real.norm_eq_abs];apply Hb;rw [abs_le];constructor <;> linarith [ht.1,ht.2,hv.1,hv.2]) (s+v) (by exact ⟨by linarith [hv.1],le_rfl⟩)
    rw [norm_sub_rev] at H
    apply H.trans
    nlinarith [mul_nonneg C0 (show 0≤u-v by linarith [hv.2])]
  have H:=norm_image_sub_le_of_norm_deriv_le_segment' (a:=0) (b:=u) (fun v _=>(dD v).hasDerivWithinAt) hd u ⟨hu.le,le_rfl⟩
  have z:D 0=0:=by dsimp [D];ring
  rw [z,sub_zero,sub_zero,Real.norm_eq_abs] at H
  rw [secondDiff,abs_div,abs_of_pos (sq_pos_of_pos hu),div_le_iff₀ (sq_pos_of_pos hu)]
  calc _≤2*C*u*u:=H
       _=_:=by ring

private theorem diff_impulse (m:ℕ)(s:ℝ):HasDerivAt (responseSite m) (deriv (responseSite m) s) s:=
  (sine_deriv _ _).differentiableAt.hasDerivAt

private theorem diff_velocity (m:ℕ)(s:ℝ):HasDerivAt (deriv (responseSite m)) (dd (responseSite m) s) s:=by
  apply DifferentiableAt.hasDerivAt
  have H:deriv (responseSite m)=fun t=>(schKernel (Site.statePoly m) t).re:=funext fun t=>(sine_deriv _ _).deriv
  rw [H];exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (unitary_d _ _)).differentiableAt

theorem near_point (n:ℕ){s U u:ℝ}(hs:0≤s)(hU:0<U)(hu:u∈Ioc 0 U):
    |secondDiff (responseSite (n+1)) s u|≤2*(16*(budget n)^4*(rapid (s+U))^n):=by
  have hr:0<rapid (s+U):=rapid_pos (by linarith)
  apply second_bound (diff_impulse _) (diff_velocity _) (by positivity) hs hu.1 hu.2
  intro t ht;exact bulk_acceleration (rapid_window ht) (below_one _).le

theorem near_integral (n:ℕ){s U:ℝ}(hs:0≤s)(hU:0<U):
    |∫u in Ioc (0:ℝ) U,secondDiff (responseSite (n+1)) s u|≤
    32*(budget n)^4*(rapid (s+U))^n*U:=by
  have H:=norm_setIntegral_le_of_norm_le_const (μ:=volume) (f:=secondDiff (responseSite (n+1)) s)
       measure_Ioc_lt_top
       (C:=2*(16*(budget n)^4*(rapid (s+U))^n)) (fun u (hu:u∈Ioc 0 U)=>by
         rw [Real.norm_eq_abs];exact near_point n hs hU hu)
  rw [Real.norm_eq_abs,Real.volume_real_Ioc_of_le hU.le,sub_zero] at H
  linarith only [H]

end
end LQG.Phenomenology.ClockReturn.Front
#print axioms LQG.Phenomenology.ClockReturn.Front.near_integral
