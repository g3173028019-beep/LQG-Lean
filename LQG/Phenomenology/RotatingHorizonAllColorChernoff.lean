import LQG.Phenomenology.RotatingHorizonAllColorTilt

/-! # Exact grand-canonical bound for all-colour rotating microstates
We bound the measured cumulative count itself, with an arbitrary number of
ordered punctures, an exact area gap, all admissible spins and actual fusion
paths. The external spin 2J has no puncture-area Boltzmann factor. -/
namespace LQG.Phenomenology.Horizon.AllSpin
open Real Finset
noncomputable section

theorem tilted_micro_bound {u β η Q:ℝ}(hu:0<u)(hb:0≤β)(hQ:Q<1)(k:ℕ)(hk:tiltPressure k u β η≤Q)
    (A:ℝ)(hA:0≤A)(c:ℕ)(hc:c≤k):
    (micro k u hu A c:ℝ)≤(1-Q)⁻¹*exp (β*A-η*c):=by
  let K:=(1-Q)⁻¹;have hK:0<K:=inv_pos.mpr (sub_pos.mpr hQ)
  have hK1:(1-Q)*K=1:=mul_inv_cancel₀ (sub_ne_zero.mpr hQ.ne')
  rw [show β*A-η*c=β*A+ -η*c by ring]
  change (micro k u hu A c:ℝ)≤K*exp (β*A+ -η*c)
  rw [exp_add,←mul_assoc]
  generalize hm:⌊A/u⌋₊=m
  induction m using Nat.strong_induction_on generalizing A c with
  | ind m ih =>
    rw [micro_step k hu hA]
    have upper:=edge_mono hc (f:=fun a d=>if colorArea u a≤A then (micro k u hu (A-colorArea u a) d:ℝ) else 0)
      (g:=fun a d=>K*exp (β*(A-colorArea u a))*exp (-η*d)) (by
        intro a ha hak d hd
        cases a with
        | zero=>omega
        | succ j=>
          by_cases hp:colorArea u (j+1)≤A
          · rw [ite_eq_left hp];exact ih _ ((budget_decreases hu hp).trans_le hm.le) _ (sub_nonneg.mpr hp) _ hd rfl
          · rw [ite_eq_right hp];positivity)
    have H:=upper.trans ((tilt_transfer k c u β η K A hK.le).trans (mul_le_mul_of_nonneg_right hk (by positivity)))
    have source:(if c=0 then (1:ℝ) else 0)≤(1-Q)*(K*exp (β*A)*exp (-η*c)):=by
      by_cases he:c=0
      · subst c;simp only [if_true,Nat.cast_zero,mul_zero,exp_zero,mul_one,←mul_assoc,hK1,one_mul];exact one_le_exp (mul_nonneg hb hA)
      · rw [ite_eq_right he];positivity [sub_pos.mpr hQ]
    linarith only [H,source]

end
end LQG.Phenomenology.Horizon.AllSpin
#print axioms LQG.Phenomenology.Horizon.AllSpin.tilted_micro_bound
