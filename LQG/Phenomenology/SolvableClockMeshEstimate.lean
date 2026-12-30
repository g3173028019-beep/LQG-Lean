import LQG.Phenomenology.SolvableClockNormalization

/-! # Controlled scalar-clock threshold scaling on the unbounded frequency ray
After rescaling the exact propagator, its channel sum is a midpoint
sum of (u−i)⁻⁴. The denominator is never zero on the ray. A single
cell is compared to the exact primitive using a locally decaying
derivative bound; this is what permits summing infinitely many cells. -/
namespace LQG.Phenomenology.ClockReturn
open Real Complex Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

def pole (t:ℝ):ℂ:=(t:ℂ)-I
def line (t:ℝ):ℂ:=(pole t)⁻¹^4
def primitive (t:ℝ):ℂ:= -((pole t)⁻¹^3)/3

theorem pole_ne (t:ℝ):pole t≠0:=by intro h;have H:=congrArg Complex.im h;simp [pole] at H

theorem line_deriv (t:ℝ):HasDerivAt line (-4/pole t^5) t:=by
  have h:HasDerivAt pole 1 t:=((hasDerivAt_id (t:ℂ)).comp_ofReal).sub_const I
  convert! (h.inv (pole_ne t)).pow 4 using 1
  simp only [Pi.inv_apply, inv_pow];field_simp [pole_ne t] <;> ring

theorem primitive_deriv (t:ℝ):HasDerivAt primitive (line t) t:=by
  have h:HasDerivAt pole 1 t:=((hasDerivAt_id (t:ℂ)).comp_ofReal).sub_const I
  convert! (((h.inv (pole_ne t)).pow 3).neg.div_const 3) using 1
  unfold line;simp only [Pi.inv_apply, inv_pow];field_simp [pole_ne t] <;> ring

theorem slope_bound {a t:ℝ}(ha:0≤a)(hat:a≤t):‖(-4:ℂ)/pole t^5‖≤8/(1+a)^2:=by
  let m:=‖pole t‖
  have hm:m^2=t^2+1:=by
    unfold m;rw [←Complex.normSq_eq_norm_sq];simp [pole,Complex.normSq_apply];ring
  have h₁:1≤m:=by nlinarith [norm_nonneg (pole t),sq_nonneg t]
  have h₅:m^2≤m^5:=pow_le_pow_right₀ h₁ (by decide)
  have h₂:(1+a)^2≤2*m^2:=by
    calc (1+a)^2 ≤ (1+t)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
         _ ≤ 2*m^2 := by nlinarith [sq_nonneg (t-1)]
  rw [norm_div,norm_neg,Complex.norm_ofNat,norm_pow,div_le_div_iff₀ (pow_pos (show 0<m by linarith) _) (by positivity)]
  linarith

theorem mesh_cell_error {a h:ℝ}(ha:0≤a)(hh:0<h)(hh1:h≤1):
    ‖(h:ℂ)*line (a+h/2)-(primitive (a+h)-primitive a)‖≤
        16*h*((1+a)⁻¹-(1+a+h)⁻¹):=by
  have hc:Continuous line:=continuous_iff_continuousAt.mpr (fun t=>(line_deriv t).continuousAt)
  have hab:a≤a+h:=by linarith
  have mid:a+h/2∈Icc a (a+h):=by constructor <;> linarith
  have hdiff:(h:ℂ)*line (a+h/2)-(primitive (a+h)-primitive a)=∫t in a..a+h,line (a+h/2)-line t:=by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>primitive_deriv t) (hc.intervalIntegrable _ _),intervalIntegral.integral_const]
    simp only [add_sub_cancel_left];rfl
  have he:∀t∈uIoc a (a+h),‖line (a+h/2)-line t‖≤(8/(1+a)^2)*h:=by
    intro t ht;rw [uIoc_of_le hab] at ht
    have H:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := line) (s := Icc a (a+h))
      (fun k _=>(line_deriv k).hasDerivWithinAt) (fun k hk=>slope_bound ha hk.1) (convex_Icc ..)
      (show t∈Icc a (a+h) from ⟨ht.1.le,ht.2⟩) mid
    apply H.trans;apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.norm_eq_abs,abs_le];constructor <;> linarith [ht.1,ht.2]
  rw [hdiff]
  have W:=intervalIntegral.norm_integral_le_of_norm_le_const he
  simp only [add_sub_cancel_left,abs_of_pos hh] at W
  apply W.trans
  let u:=1+a
  have hu:0<u:=by unfold u;positivity
  have hu':0<u+h:=by positivity
  have e:u⁻¹-(u+h)⁻¹=h/(u*(u+h)):=by field_simp [hu.ne',hu'.ne'];ring
  change 8/u^2*h*h≤16*h*(u⁻¹-(u+h)⁻¹);rw [e]
  have hz:u+h≤2*u:=by unfold u;linarith
  calc _=(8*h^2)/(u^2):=by ring
       _≤(16*h^2)/(u*(u+h)):=by
          rw [div_le_div_iff₀ (sq_pos_of_pos hu) (mul_pos hu hu')]
          nlinarith [mul_le_mul_of_nonneg_left hz (show 0≤8*h^2*u by positivity)]
       _=_:=by ring

end
end LQG.Phenomenology.ClockReturn
#print axioms LQG.Phenomenology.ClockReturn.mesh_cell_error
