import LQG.Phenomenology.SolvableClockWDWCharacteristic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # A non-asymptotic second-order error for the lattice radiation front
The exact quantile satisfies Q_N(v)-log(4N)+log v=log(y coth y),
y=v/(4N). On the *entire* positive half-line this error lies in [0,y²/3].
The bound is integrable against the original exponential quantile weight. -/
namespace LQG.Phenomenology.ClockReturn.WDW
open LQG.Phenomenology.ClockReturn.Front LQG.Phenomenology.ClockReturn.Quadrature Real Set
noncomputable section

private theorem rising {f g:ℝ→ℝ}(h:∀t,HasDerivAt f (g t) t)(d:∀t,0≤t→0≤g t)
    {x:ℝ}(hx:0≤x):f 0≤f x:=by
  have m:MonotoneOn f (Ici 0):=monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    (fun t _=>(h t).continuousAt.continuousWithinAt) (fun t _=>(h t).hasDerivWithinAt)
    (fun t ht=>d t (interior_subset ht))
  exact m (by simp) hx hx

theorem coth_quadratic {y:ℝ}(hy:0<y):
    1≤y*Real.cosh y/Real.sinh y ∧ y*Real.cosh y/Real.sinh y≤1+y^2/3:=by
  have d1(t:ℝ):HasDerivAt (fun x=>x*cosh x-sinh x) (t*sinh t) t:=by
    apply (((hasDerivAt_id t).mul (hasDerivAt_cosh _)).sub (hasDerivAt_sinh _)).congr_deriv
    dsimp;ring
  have a(t:ℝ)(ht:0≤t):0≤t*cosh t-sinh t:=by
    simpa using (rising d1 (fun s hs=>mul_nonneg hs (sinh_nonneg_iff.mpr hs)) ht)
  have d2(t:ℝ):HasDerivAt (fun x=>(1+x^2/3)*sinh x-x*cosh x) (t/3*(t*cosh t-sinh t)) t:=by
    have dx:HasDerivAt (fun x:ℝ=>x^2) (2*t) t:=by simpa using hasDerivAt_pow 2 t
    apply ((((dx.div_const 3).const_add 1).mul (hasDerivAt_sinh _)).sub ((hasDerivAt_id _).mul (hasDerivAt_cosh _))).congr_deriv
    dsimp;ring
  have b:0≤(1+y^2/3)*sinh y-y*cosh y:=by
    simpa using (rising d2 (fun t ht=>mul_nonneg (by positivity) (a t ht)) hy.le)
  have h:=sinh_pos_iff.mpr hy
  exact ⟨(le_div_iff₀ h).mpr (by linarith [a y hy.le]),(div_le_iff₀ h).mpr (by linarith)⟩

def radialDelay(y:ℝ):ℝ:=log (y*cosh y/sinh y)

theorem radialDelay_range {y:ℝ}(hy:0<y):0≤radialDelay y ∧ radialDelay y≤y^2/3:=by
  have h:=coth_quadratic hy
  exact ⟨log_nonneg h.1,(log_le_sub_one_of_pos (one_pos.trans_le h.1)).trans (by linarith [h.2])⟩

theorem quantile_coth (n:ℕ){v:ℝ}(hv:0<v):
    timeQ n v-centerTime n+log v=radialDelay (v/(4*count n)):=by
  let y:=v/(4*count n)
  have hn:=count_pos n;have hy:0<y:=by dsimp [y];positivity
  let e:=exp y
  have hp:0<e:=exp_pos _
  have hq:exp (-inlet n v)=(e^2)⁻¹:=by
    rw [Real.exp_neg,show inlet n v=y+y by dsimp [y,inlet];ring,Real.exp_add];simp only [e,pow_two]
  have e1:1<e:=Real.one_lt_exp_iff.mpr hy
  have ee:e^2≠1:=by nlinarith [sq_nonneg (e-1)]
  have d:0<1-exp (-inlet n v):=by apply sub_pos.mpr;apply Real.exp_lt_one_iff.mpr;unfold inlet;apply neg_lt_zero.mpr;positivity
  have c:0<4*count n:=by positivity
  change log ((1+exp (-inlet n v))/(1-exp (-inlet n v)))-log (4*count n)+log v=log (y*cosh y/sinh y)
  rw [←log_div (by positivity) c.ne',←log_mul (by positivity) hv.ne']
  congr 1
  rw [hq,cosh_eq,sinh_eq,exp_neg,show exp y=e by rfl]
  have s:e-e⁻¹≠0:=by
    by_contra z;have t:e=e⁻¹:=sub_eq_zero.mp z
    have g:e*e=e⁻¹*e:=congrArg (fun u:ℝ=>u*e) t
    rw [inv_mul_cancel₀ hp.ne'] at g;exact ee (by simpa [pow_two] using g)
  have t:1-(e^2)⁻¹≠0:=by rw [←hq];exact d.ne'
  unfold y;field_simp [hp.ne',hn.ne',t,s] <;> ring

theorem quantile_finite_error (n:ℕ){v:ℝ}(hv:0<v):
    0≤timeQ n v-centerTime n+log v ∧ timeQ n v-centerTime n+log v≤v^2/(48*(count n)^2):=by
  rw [quantile_coth n hv];convert radialDelay_range (show 0<v/(4*count n) by positivity [count_pos n]) using 2;ring

end
end LQG.Phenomenology.ClockReturn.WDW
#print axioms LQG.Phenomenology.ClockReturn.WDW.quantile_finite_error
