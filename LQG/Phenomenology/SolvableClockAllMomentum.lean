import LQG.Phenomenology.SolvableClockStripEstimate

/-! # Positive volume-moment states have analytic spectra at *all* real energies
This treats every real momentum, not just the band at k=0. For a
finite moment the physical volume expansion now also converges pointwise
along the entire real axis, before comparison with the L² representative. -/
namespace LQG.Phenomenology.ClockReturn.Dirichlet
open LQG.Phenomenology.ClockReturn.Site Complex Real Metric Set
noncomputable section

private theorem weighted_sum {c:ℕ→ℂ}{a r C:ℝ}(hm:FinMoment a c)(hr:4*r<a)(hC:0≤C):
    Summable fun n:ℕ=>‖c n‖*(C*((n:ℝ)+1)^(2*r-1/2)):=by
  have htail:Summable (fun n:ℕ=>C^2*((n:ℝ)+1)^(4*r-1-a)):=by
    have hs:=Real.summable_nat_rpow.mpr (by linarith:4*r-1-a < -1)
    simpa only [Nat.cast_add,Nat.cast_one] using ((summable_nat_add_iff 1).mpr hs).mul_left (C^2)
  apply (hm.add htail).of_nonneg_of_le (fun n=>by positivity);intro n
  let N:ℝ:=(n:ℝ)+1;have hN:0<N:=by unfold N;positivity
  let x:=N^(a/2)*‖c n‖;let y:=C*N^(2*r-1/2-a/2)
  have hsq (t:ℝ):(N^t)^2=N^(2*t):=by rw [sq,←rpow_add hN];congr 1;ring
  have hx:x^2=N^a*‖c n‖^2:=by unfold x;rw [mul_pow,hsq];congr 2;ring
  have hy:y^2=C^2*N^(4*r-1-a):=by unfold y;rw [mul_pow,hsq];congr 2;ring
  have hxy:x*y=‖c n‖*(C*N^(2*r-1/2)):=by
    unfold x y;rw [show (2*r-1/2)=a/2+(2*r-1/2-a/2) by ring,rpow_add hN];ring
  change ‖c n‖*(C*N^(2*r-1/2))≤N^a*‖c n‖^2+C^2*N^(4*r-1-a)
  rw [←hxy,←hx,←hy];nlinarith [sq_nonneg (x-y),sq_nonneg x,sq_nonneg y]

theorem all_real_energy {a:ℝ}{c:ℕ→ℂ}(ha:0<a)(hm:FinMoment a c)(x:ℝ):
    AnalyticAt ℂ (spectrum c) (x:ℂ) ∧ Summable fun n=>c n*mode (x:ℂ) n:=by
  obtain ⟨hr,_,he⟩:=radius_facts ha
  by_cases hx:x=0
  · subst x;simpa using ⟨(spectral_analytic ha hm) 0 (mem_ball_self hr),terms_summable ha hm (mem_ball_self hr)⟩
  let X:ℂ:=x;let r:=radius a;let d:=min r (‖X‖/2);let R:=‖X‖+d;let b:=‖X‖/2
  have hb:0<b:=by unfold b;apply half_pos;exact norm_pos_iff.mpr (by unfold X;exact_mod_cast hx)
  have hd:0<d:=lt_min hr hb
  have hR:0<R:=by unfold R;positivity
  let C:ℝ:=(1/2+R)*Real.exp (2*remainderCost R)/b
  have hC:0≤C:=by unfold C;positivity
  let v:=fun n:ℕ=>‖c n‖*(C*((n:ℝ)+1)^(2*r-1/2))
  have hs:Summable v:=weighted_sum hm (by unfold r;linarith) hC
  have hB (n:ℕ)(z:ℂ)(hz:z∈ball X d):‖c n*mode z n‖≤v n:=by
    have hdist:‖z-X‖<d:=by simpa [dist_eq_norm] using hz
    have hnorm:=abs_lt.mp ((abs_norm_sub_norm_le z X).trans_lt hdist)
    have him:|z.im|≤r:=by
      have hi:=abs_im_le_norm (z-X)
      simp only [X,sub_im,ofReal_im,sub_zero] at hi
      exact hi.trans (hdist.le.trans (min_le_left _ _))
    have hi:‖z‖≤R:=by unfold R;linarith [hnorm.2]
    have lo:b≤‖z‖:=by unfold b;linarith [hnorm.1,min_le_right r (‖X‖/2)]
    rw [norm_mul];exact mul_le_mul_of_nonneg_left (window_mode him hi hb lo n) (norm_nonneg _)
  refine ⟨?_,Summable.of_norm (hs.of_nonneg_of_le (fun _=>norm_nonneg _) (fun n=>hB n X (mem_ball_self hd)))⟩
  apply (DifferentiableOn.analyticOnNhd (s:=ball X d) _ isOpen_ball) X (mem_ball_self hd)
  apply Complex.differentiableOn_tsum_of_summable_norm hs _ isOpen_ball hB
  intro n;exact ((differentiable_const (c n)).mul (((statePoly n).map ofRealHom).differentiable.comp (differentiable_id.pow 2))).differentiableOn

theorem real_analytic_energy {a:ℝ}{c:ℕ→ℂ}(ha:0<a)(hm:FinMoment a c):
    AnalyticOnNhd ℝ (fun x:ℝ=>spectrum c (x:ℂ)) univ:=by
  intro x _;exact (all_real_energy ha hm x).1.restrictScalars.comp (ofRealCLM.analyticAt x)

end
end LQG.Phenomenology.ClockReturn.Dirichlet
#print axioms LQG.Phenomenology.ClockReturn.Dirichlet.real_analytic_energy
