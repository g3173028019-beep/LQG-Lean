import LQG.SpinFoam.OffPeakAngularFactors

/-! The resolved polynomial symbol is the *actual* directional derivative
of the nonlinear Lorentzian coherent face, including the oscillatory
principal-series logarithm. Clearing two radial factors and the overlap
avoids dividing by an angular zero; it is not a separate model phase. -/
namespace LQG.SpinFoam.AngularTriangle.Projective
open Complex Matrix
open scoped ComplexConjugate
noncomputable section
def phase(p:ℝ)(a b:Spinor):ℂ:=exp (↑(p*Real.log (sizeSq b/sizeSq a))*I)
theorem phase_unit(p:ℝ)(a b:Spinor):‖phase p a b‖=1:=Complex.norm_exp_ofReal_mul_I _
theorem angular_base {a b:Spinor}(ua:sizeSq a=1)(ub:sizeSq b=1){s t:ℝ}(sp:0<s)(tp:0<t)(ξ η:Spinor):
    angular (scale s a) (scale t b) ξ η=crossQ a b ξ (antipode η):=by
  rw [angular,Real.sqrt_mul (sizeSq_nonneg _),length_scale ua sp,length_scale ub tp,ofReal_mul,herm_scale_left,herm_scale_right,conj_ofReal]
  unfold crossQ;field_simp
theorem jet_algebra(n:ℕ)(p s t:ℝ)(sp:0<s)(tp:0<t)(E v w l r h k:ℂ):
    (s:ℂ)*t*(E*((p:ℂ)*(2:ℂ)*((w.re:ℂ)/t-(v.re:ℂ)/s)*I)*(h*k)^(n+1)+
      E*((n+1:ℕ):ℂ)*(h*k)^n*(((l-h*v.re)/s)*k+h*((r-k*w.re)/t)))=
    E*(h*k)^n*cleared (n+1) p s t v w l r h k:=by
  rw [pow_succ];unfold cleared
  have s0:(s:ℂ)≠0:=ofReal_ne_zero.mpr sp.ne';have t0:(t:ℂ)≠0:=ofReal_ne_zero.mpr tp.ne'
  field_simp;ring
theorem actual_cleared {a b ξ η:Spinor}(ua:sizeSq a=1)(ub:sizeSq b=1){s t:ℝ}(sp:0<s)(tp:0<t)(α β:Spinor)(n:ℕ)(p:ℝ):
    (s:ℂ)*t*deriv (fun u=>coherentKernel (n+1) p (spinLine (scale s a) α u) (spinLine (scale t b) β u) ξ η) 0=
      phase p (scale s a) (scale t b)*(crossQ a b ξ (antipode η))^n * cleared (n+1) p s t
        (herm a α) (herm b β) (herm α ξ) (herm (antipode η) β) (herm a ξ) (herm (antipode η) b):=by
  have P:=((((relative_log_tangent α β (scaled_nonzero ua sp) (scaled_nonzero ub tp)).const_mul p).ofReal_comp).mul_const I).cexp
  have A:=(actual_angular (ξ:=ξ) (η:=η) ua ub sp tp α β).fun_pow (n+1)
  have H:=(P.fun_mul A).deriv
  change _ * deriv _ _=_;rw [show deriv (fun u=>coherentKernel (n+1) p (spinLine (scale s a) α u) (spinLine (scale t b) β u) ξ η) 0=_ from H]
  simp only [spinLine_zero,angular_base ua ub sp tp,scaled_cov ua sp,scaled_cov ub tp,div_ofReal_re,ofReal_mul,ofReal_sub,ofReal_div,ofReal_ofNat,Nat.add_sub_cancel]
  convert jet_algebra n p s t sp tp (phase p (scale s a) (scale t b)) (herm a α) (herm b β) (herm α ξ) (herm (antipode η) β) (herm a ξ) (herm (antipode η) b) using 1 <;>unfold phase crossQ <;>simp only [ofReal_mul] <;>ring
#print axioms actual_cleared
end
end LQG.SpinFoam.AngularTriangle.Projective
