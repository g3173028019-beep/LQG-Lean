import LQG.Kinematics.ChargeSpinor
/-! For every internal flux axis, construct one SU(2) gauge rotation
which reverses its entire one-parameter subgroup at all angles at once.
This is local internal gauge covariance, not reversal of the surface. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface.Reflection
open SpinAxis
set_option backward.isDefEq.respectTransparency false
def dot (e d:Direction) : ℝ := e.x*d.x+e.y*d.y+e.z*d.z
theorem perpendicular (d:Direction) : ∃e:Direction,dot e d=0 := by
  let r:=Real.sqrt (d.x^2+d.y^2)
  have sq:r^2=d.x^2+d.y^2:=Real.sq_sqrt (by positivity)
  by_cases hz:r=0
  · have hx:d.x=0:=by nlinarith [sq_nonneg d.x,sq_nonneg d.y]
    exact ⟨⟨1,0,0,by norm_num⟩,by simp [dot,hx]⟩
  · have norm:(-d.y/r)^2+(d.x/r)^2+0^2=1:=by
      field_simp [hz];nlinarith
    exact ⟨⟨-d.y/r,d.x/r,0,norm⟩,by unfold dot;dsimp;ring⟩
theorem anti {d e:Direction} (h:dot e d=0) :
    (curve e Real.pi).val*(curve d Real.pi).val = -((curve d Real.pi).val*(curve e Real.pi).val) := by
  unfold dot at h
  ext i j;fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [curve,pairMat,spinA,spinB,Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im] <;> linarith
def flip (d:Direction):SU2:=curve (perpendicular d).choose Real.pi
theorem flip_subgroup (d:Direction) (t:ℝ) : flip d*curve d t=curve d (-t)*flip d := by
  apply Subtype.ext
  change (flip d).val*(curve d t).val=(curve d (-t)).val*(flip d).val
  rw [Charge.curve_linear d t,Charge.curve_linear d (-t)]
  simp only [neg_div,Real.sin_neg,Real.cos_neg,Complex.ofReal_neg,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul,neg_smul]
  have h:(flip d).val*(curve d Real.pi).val= -((curve d Real.pi).val*(flip d).val):=anti (perpendicular d).choose_spec
  rw [h,smul_neg,Matrix.neg_mul,Matrix.smul_mul]
#print axioms flip_subgroup
end LQG.Kinematics.Graph.PL.Surface.Reflection
