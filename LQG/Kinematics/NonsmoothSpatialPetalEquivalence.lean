import LQG.Kinematics.IntrinsicFiveTangentPetals
/-! Sharp dependence on ambient regularity: an explicit continuous
invertible spatial shear maps every segment in one compact five-petal
graph to the corresponding segment in any other, preserving orientation
and the endpoints. It need not be a regular analytic diffeomorphism;
no unitary action on the whole analytic AL space is inferred. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Tangents.Wild
open PL Set
set_option backward.isDefEq.respectTransparency false
def cap (x:ℝ):ℝ:=max 0 (bump x)
def lift (x z:ℝ):ℝ:=min (cap x) (max 0 (2*z-3*cap x))
def shift (d:ℝ) (p:Point):Point:=![p 0,p 1+d*lift (p 0) (p 2),p 2]
theorem cts (d:ℝ):Continuous (shift d):=by
  apply continuous_pi;intro i;fin_cases i
  · exact continuous_apply 0
  · change Continuous (fun p:Point=>p 1+d*min (max 0 (p 0*(1-p 0))) (max 0 (2*p 2-3*max 0 (p 0*(1-p 0)))));fun_prop
  · exact continuous_apply 2
def shear (d:ℝ):Point≃ₜPoint where
  toFun:=shift d
  invFun:=shift (-d)
  left_inv p:=by funext i;fin_cases i <;> norm_num [shift] <;> ring
  right_inv p:=by funext i;fin_cases i <;> norm_num [shift] <;> ring
  continuous_toFun:=cts d
  continuous_invFun:=cts (-d)
theorem bounds {x:ℝ} (hx:x∈Icc 0 1):0≤bump x ∧ bump x≤1/4:=by
  constructor;exact mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  unfold bump;nlinarith [sq_nonneg (x-1/2)]
theorem low {x b e:ℝ} (hx:x∈Icc 0 1) (hb:b≤1) (he:e≤1):
    lift x (b*bump x+e*(bump x)^2)=0:=by
  obtain ⟨a,c⟩:=bounds hx
  have B:=mul_le_mul_of_nonneg_right hb a
  have E:=mul_le_mul_of_nonneg_right he (sq_nonneg (bump x))
  have z:2*(b*bump x+e*(bump x)^2)-3*bump x≤0:=by nlinarith [mul_nonneg a (by linarith :0≤1-2*bump x)]
  rw [lift,cap,max_eq_right a,max_eq_left z,min_eq_right a]
theorem high {x e:ℝ} (hx:x∈Icc 0 1) (he:0≤e):lift x (2*bump x+e*(bump x)^2)=bump x:=by
  have a:=(bounds hx).1
  have l:bump x≤2*(2*bump x+e*(bump x)^2)-3*bump x:=by nlinarith [mul_nonneg he (sq_nonneg (bump x))]
  rw [lift,cap,max_eq_right a,max_eq_right (a.trans l),min_eq_left l]
#print axioms shear
#print axioms low
#print axioms high
end LQG.Kinematics.Graph.AnalyticLines.Tangents.Wild
