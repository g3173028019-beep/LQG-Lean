import LQG.SpinFoam.ResolvedAngularSymbol

/-! Actual decomposed derivatives of the two coherent angular legs,
without assuming the incident state equals its transported boundary
ray. Positive lengths s,t are retained explicitly; multiplying by them
gives finite derivatives on the resolved compactification. -/
namespace LQG.SpinFoam.AngularTriangle.Projective
open Complex Matrix
open scoped ComplexConjugate
noncomputable section
theorem length_scale{a:Spinor}(ua:sizeSq a=1){s:ℝ}(sp:0<s):Real.sqrt (sizeSq (scale s a))=s:=by
  rw [sizeSq_scale,normSq_ofReal,ua,mul_one,Real.sqrt_mul_self sp.le]
theorem size_scale{a:Spinor}(ua:sizeSq a=1)(s:ℝ):sizeSq (scale s a)=s*s:=by simp [sizeSq_scale,normSq_ofReal,ua]
theorem scaled_nonzero{a:Spinor}(ua:sizeSq a=1){s:ℝ}(sp:0<s):scale s a≠(0,0):=by
  intro h;have H:=size_scale ua s;rw [h] at H;simp [sizeSq] at H;rcases H with h|h <;>linarith
theorem scaled_cov{a:Spinor}(ua:sizeSq a=1){s:ℝ}(sp:0<s)(α:Spinor):
    covSlope (scale s a) α=herm a α / (s:ℂ):=by
  simp only [covSlope,herm_scale_left,conj_ofReal,size_scale ua,ofReal_mul]
  field_simp [sp.ne']
theorem normalized_leg {a:Spinor}(ua:sizeSq a=1){s:ℝ}(sp:0<s)(α:Spinor)(f:ℝ→ℂ){l h:ℂ}
    (F:HasDerivAt f l 0)(f0:f 0=s*h):
    HasDerivAt (fun x=> f x/(Real.sqrt (sizeSq (spinLine (scale s a) α x)):ℝ))
      ((l-h*(herm a α).re)/s) 0:=by
  have P:((s:ℝ):ℂ)≠0:=ofReal_ne_zero.mpr sp.ne'
  have L:=sqrt_size_tangent α (scaled_nonzero ua sp)
  rw [length_scale ua sp,scaled_cov ua sp,Complex.div_ofReal_re] at L
  have same:s*((herm a α).re/s)=(herm a α).re:=by field_simp
  rw [same] at L
  have ll:=F.div L.ofReal_comp (by simpa [length_scale ua sp] using P)
  apply ll.congr_deriv
  rw [f0,spinLine_zero,length_scale ua sp];field_simp
theorem actual_angular {a b ξ η:Spinor}(ua:sizeSq a=1)(ub:sizeSq b=1){s t:ℝ}(sp:0<s)(tp:0<t)(α β:Spinor):
    let h:=herm a ξ
    let k:=herm (antipode η) b
    let l:=herm α ξ
    let r:=herm (antipode η) β
    let v:=herm a α
    let w:=herm b β
    HasDerivAt (fun x=>angular (spinLine (scale s a) α x) (spinLine (scale t b) β x) ξ η)
      (((l-h*v.re)/s)*k+h*((r-k*w.re)/t)) 0:=by
  dsimp only
  have e(A B:Spinor):angular A B ξ η=
      (herm A ξ/(Real.sqrt (sizeSq A):ℝ))*(herm (antipode η) B/(Real.sqrt (sizeSq B):ℝ)):=by
    rw [angular,Real.sqrt_mul (sizeSq_nonneg _),ofReal_mul,div_mul_div_comm]
  simp_rw [e]
  have L:=normalized_leg (h:=herm a ξ) ua sp α (fun x=>herm (spinLine (scale s a) α x) ξ) (spinLine_left_deriv ..) (by simp [herm_scale_left])
  have R:=normalized_leg (h:=herm (antipode η) b) ub tp β (fun x=>herm (antipode η) (spinLine (scale t b) β x)) (spinLine_right_deriv ..) (by simp [herm_scale_right])
  apply (L.fun_mul R).congr_deriv
  simp only [spinLine_zero,herm_scale_left,herm_scale_right,conj_ofReal,length_scale ua sp,length_scale ub tp];field_simp
#print axioms normalized_leg
#print axioms actual_angular
end
end LQG.SpinFoam.AngularTriangle.Projective
