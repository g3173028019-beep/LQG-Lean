import LQG.Phenomenology.SolvableClockWDWFiniteRate

/-! # Quartic control of the radial clock correction
At any positive y, 0≤y²/3−log(y coth y)≤y⁴/6. This global estimate makes
termwise control of the leading lattice correction possible even near the
exponential quantile's far endpoint, without an arbitrary cutoff. -/
namespace LQG.Phenomenology.ClockReturn.WDW
open LQG.Phenomenology.ClockReturn.Front LQG.Phenomenology.ClockReturn.Quadrature Real Set
noncomputable section

private theorem increase {f g:ℝ→ℝ}(d:∀t,HasDerivAt f (g t) t)
    (h:∀t,0≤t→0≤g t){y:ℝ}(hy:0≤y):f 0≤f y:=by
  have m:MonotoneOn f (Ici 0):=monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    (fun t _=>(d t).continuousAt.continuousWithinAt) (fun t _=>(d t).hasDerivWithinAt)
    (fun t ht=>h t (interior_subset ht))
  exact m (by simp) hy hy

theorem coth_cubic {y:ℝ}(hy:0≤y):
    y^3/3≤y*cosh y-sinh y:=by
  have d(t:ℝ):HasDerivAt (fun x=>x*cosh x-sinh x-x^3/3) (t*(sinh t-t)) t:=by
    have h:HasDerivAt (fun x:ℝ=>x^3) (3*t^2) t:=by convert hasDerivAt_pow 3 t using 1 <;> norm_num
    apply ((((hasDerivAt_id t).mul (hasDerivAt_cosh _)).sub (hasDerivAt_sinh _)).sub (h.div_const 3)).congr_deriv
    dsimp;ring
  have hp(t:ℝ)(ht:0≤t):0≤t*(sinh t-t):=mul_nonneg ht (sub_nonneg.mpr (self_le_sinh_iff.mpr ht))
  have z:=increase d hp hy;norm_num at z;linarith

theorem sech_quadratic {y:ℝ}(hy:0≤y):
    1-(cosh y)⁻¹≤y^2/2:=by
  have d(t:ℝ):HasDerivAt (fun x=>(x^2/2)*cosh x-cosh x+1)
      ((t*cosh t-sinh t)+(t^2/2)*sinh t) t:=by
    have h:HasDerivAt (fun x:ℝ=>x^2) (2*t) t:=by simpa using hasDerivAt_pow 2 t
    apply (((((h.div_const 2).mul (hasDerivAt_cosh _)).sub (hasDerivAt_cosh _)).add_const 1)).congr_deriv
    ring
  have hp(t:ℝ)(ht:0≤t):0≤(t*cosh t-sinh t)+t^2/2*sinh t:=
    add_nonneg ((by positivity:0≤t^3/3).trans (coth_cubic ht)) (mul_nonneg (by positivity) (sinh_nonneg_iff.mpr ht))
  have E:=increase d hp hy;norm_num at E
  rw [←one_div,sub_le_comm,le_div_iff₀ (cosh_pos _)]
  linarith

theorem radialDelay_fourth {y:ℝ}(hy:0<y):
    0≤y^2/3-radialDelay y ∧ y^2/3-radialDelay y≤y^4/6:=by
  have hs:=sinh_pos_iff.mpr hy;have hc:=cosh_pos y
  have p:=one_sub_inv_le_log_of_pos (div_pos (mul_pos hy hc) hs)
  have e:1-(y*cosh y/sinh y)⁻¹=(y*cosh y-sinh y)/(y*cosh y):=by
    field_simp [hs.ne',hy.ne',hc.ne']
  have lower:y^2/(3*cosh y)≤radialDelay y:=by
    rw [e] at p
    apply le_trans _ p
    rw [div_le_div_iff₀ (by positivity) (mul_pos hy hc)]
    nlinarith only [mul_le_mul_of_nonneg_right (coth_cubic hy.le) (show 0≤3*cosh y by positivity)]
  have b:=mul_le_mul_of_nonneg_left (sech_quadratic hy.le) (show 0≤y^2/3 by positivity)
  exact ⟨sub_nonneg.mpr (radialDelay_range hy).2,by
    have e1:y^2/3*(1-(cosh y)⁻¹)=y^2/3-y^2/(3*cosh y):=by ring
    rw [e1] at b;nlinarith only [b,lower]⟩

theorem quantile_quartic (n:ℕ){v:ℝ}(hv:0<v):
    let δ:=timeQ n v-centerTime n+log v
    |δ-v^2/(48*(count n)^2)|≤v^4/(1536*(count n)^4):=by
  dsimp only;rw [quantile_coth n hv]
  let y:=v/(4*count n)
  have h:=radialDelay_fourth (y:=y) (by dsimp [y];positivity [count_pos n])
  rw [show v^2/(48*(count n)^2)=y^2/3 by dsimp [y];ring,show v^4/(1536*(count n)^4)=y^4/6 by dsimp [y];ring]
  rw [abs_sub_comm,abs_of_nonneg h.1];exact h.2

end
end LQG.Phenomenology.ClockReturn.WDW
#print axioms LQG.Phenomenology.ClockReturn.WDW.quantile_quartic
