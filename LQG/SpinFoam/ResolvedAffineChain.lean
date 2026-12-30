import LQG.SpinFoam.ResolvedAffineField

/-! The polynomial lifted vector is the actual derivative, scaled by both
physical endpoint lengths, of the independently normalized polar drawing.
All symbols differentiated on the compactification pull back by the
ordinary chain rule; the statement has no unknown growth assumptions. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open Complex Matrix
noncomputable section
def draw(M N:Mat2)(z:Spinor):V:=
  (![(fun i j=>M i j),(fun i j=>N i j)],![z,unitRay (pull M z),unitRay (pull N z)],![mag (pull M z),mag (pull N z)])
theorem pull_line(M:Mat2)(z w:Spinor)(t:ℝ):pull M (spinLine z w t)=spinLine (pull M z) (pull M w) t:=by apply Prod.ext <;>simp [pull,spinLine] <;>ring
theorem weighted_mag{a:Spinor}(ua:sizeSq a=1){s:ℝ}(sp:0<s)(t:ℝ)(α:Spinor):
    HasDerivAt (fun v=>mag (spinLine (scale s a) α (s*t*v))) (s*t*(herm a α).re) 0:=by
  have lin:HasDerivAt (fun v:ℝ=>s*t*v) (s*t) 0:=by simpa using (hasDerivAt_id' (0:ℝ)).const_mul (s*t)
  have H:HasDerivAt (fun v=>mag (spinLine (scale s a) α v)) (herm a α).re (s*t*0):=by simpa using mag_derivative ua sp α
  simpa only [Function.comp_def,mul_comm (s*t)] using H.comp 0 lin
theorem weighted_ray(z w:Spinor)(s t:ℝ):HasDerivAt (fun v=>spinLine z w (s*t*v)) (scale (s*t) w) 0:=by
  have lin:HasDerivAt (fun v:ℝ=>s*t*v) (s*t) 0:=by simpa using (hasDerivAt_id' (0:ℝ)).const_mul (s*t)
  have H:HasDerivAt (spinLine z w) w (s*t*0):=by simpa using spinLine_hasDeriv z w
  apply (H.scomp 0 lin).congr_deriv
  apply Prod.ext <;>simp [scale,Complex.real_smul,ofReal_mul]
theorem lift_curve(M N:Mat2)(z w:Spinor)(ma:pull M z≠(0,0))(nb:pull N z≠(0,0)):
    let s:=mag (pull M z);let t:=mag (pull N z)
    HasDerivAt (fun v=>draw M N (spinLine z w (s*t*v))) (step w (draw M N z)) 0:=by
  let s:=mag (pull M z);let t:=mag (pull N z)
  have hM:=weighted_leg (unitRay_norm ma) (mag_pos ma) t (pull M w)
  have hN:=weighted_leg (unitRay_norm nb) (mag_pos nb) s (pull N w)
  have lM:=weighted_mag (unitRay_norm ma) (mag_pos ma) t (pull M w)
  have lN:=weighted_mag (unitRay_norm nb) (mag_pos nb) s (pull N w)
  rw [scale_mag ma] at hM lM;rw [scale_mag nb] at hN lN
  simp only [draw,step,mat,ray,len,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Matrix.of_apply]
  apply HasDerivAt.prodMk (hasDerivAt_const _ _);apply HasDerivAt.prodMk
  · apply hasDerivAt_pi.mpr;intro i;fin_cases i
    · exact weighted_ray _ _ _ _
    · change HasDerivAt (fun v=>unitRay (pull M (spinLine z w (s*t*v)))) (scale t (tang _ (pull M w))) 0
      simp_rw [pull_line];exact hM
    · change HasDerivAt (fun v=>unitRay (pull N (spinLine z w (s*t*v)))) (scale s (tang _ (pull N w))) 0
      simp_rw [pull_line];rw [mul_comm s t];exact hN
  · apply hasDerivAt_pi.mpr;intro i;fin_cases i
    · change HasDerivAt (fun v=>mag (pull M (spinLine z w (s*t*v)))) (s*t*(herm _ (pull M w)).re) 0
      simp_rw [pull_line];exact lM
    · change HasDerivAt (fun v=>mag (pull N (spinLine z w (s*t*v)))) (s*t*(herm _ (pull N w)).re) 0
      simp_rw [pull_line];rw [mul_comm s t];exact lN
#print axioms lift_curve
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
