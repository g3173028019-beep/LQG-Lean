import LQG.SpinFoam.GroupSpinorChart

/-! The real attenuation of the *coupled* moving Lorentz frames and
projective spinor, for an aligned wedge. Its negative Hessian is a
positive sum of two squares; the lower triangular frame variations
can cancel only by a common, uniquely fixed CP¹ displacement. -/
namespace LQG.SpinFoam.GroupHessian
open Complex Real Filter Matrix
open scoped Topology
noncomputable section

def endDrop(A:ℂ)(x:Jet)(w:ℂ)(t:ℝ):ℝ:=
  Complex.normSq (A⁻¹*hi x t*(x.c+w))/sizeSq (along A x w t 0 0)
def peak(d:ℝ→ℝ)(t:ℝ):ℝ:=Real.log (1-t^2*d t)
def peakPrime(d:ℝ→ℝ)(t:ℝ):ℝ:= -(2*t*d t+t^2*deriv d t)/(1-t^2*d t)

theorem peak_ne {d:ℝ→ℝ}(hd:ContDiff ℝ 2 d):∀ᶠ t:ℝ in 𝓝 0,1-t^2*d t≠0:=
  ((continuous_const.sub ((continuous_id.pow 2).mul hd.continuous)).continuousAt.eventually_ne (by norm_num : 1-(0:ℝ)^2*d 0≠0))
theorem peak_first{d:ℝ→ℝ}(hd:ContDiff ℝ 2 d)(t:ℝ)(h:1-t^2*d t≠0):HasDerivAt (peak d) (peakPrime d t) t:=by
  have H:=(hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_pow 2 t).mul ((hd.differentiable (by decide) t).hasDerivAt))
  apply (H.log h).congr_deriv;dsimp [peakPrime];ring
theorem peak_second{d:ℝ→ℝ}(hd:ContDiff ℝ 2 d):HasDerivAt (deriv (peak d)) (-2*d 0) 0:=by
  have u:=hasDerivAt_id' (0:ℝ);have v:=hasDerivAt_pow 2 (0:ℝ)
  have p:=(hd.differentiable (by decide) (0:ℝ)).hasDerivAt;have z:=(hd.differentiable_deriv_two (0:ℝ)).hasDerivAt
  have num:=((((u.const_mul 2).mul p).add (v.mul z))).neg
  have den:=(hasDerivAt_const 0 (1:ℝ)).sub (v.mul p)
  have Q:HasDerivAt (peakPrime d) (-2*d 0) 0:=by apply (num.div den (by norm_num)).congr_deriv;simp
  apply Q.congr_of_eventuallyEq;filter_upwards [peak_ne hd] with t ht;exact (peak_first hd t ht).deriv

theorem along_nonzero{A:ℂ}(A0:A≠0)(x:Jet)(w:ℂ)(t:ℝ):along A x w t 0 0≠(0,0):=by
  rw [←true_transport A0];exact transport_ne_zero _ (by simp)
theorem end_smooth{A:ℂ}(A0:A≠0)(x:Jet)(w:ℂ):ContDiff ℝ 2 (endDrop A x w):=by
  have q(t:ℝ):sizeSq (along A x w t 0 0)≠0:=(sizeSq_pos (along_nonzero A0 x w t)).ne'
  have ofR:ContDiff ℝ 2 (fun t:ℝ=>(t:ℂ)):=Complex.ofRealCLM.contDiff
  have normSmooth (f:ℝ→ℂ)(hf:ContDiff ℝ 2 f):ContDiff ℝ 2 (fun t=>Complex.normSq (f t)):=by
    have R:=Complex.reCLM.contDiff.comp hf;have I:=Complex.imCLM.contDiff.comp hf
    exact (R.mul R).add (I.mul I)
  apply ContDiff.div _ _ q
  · apply normSmooth;unfold hi;fun_prop
  · apply ContDiff.add <;> apply normSmooth <;> simp only [along,h,hi] <;> fun_prop
theorem end_exact{A:ℂ}(A0:A≠0)(x:Jet)(w:ℂ)(t:ℝ):
    projection (along A x w t 0 0) (1,0)=1-t^2*endDrop A x w t:=by
  let z:=along A x w t 0 0
  have p:=sizeSq_pos (along_nonzero A0 x w t)
  have m:z.2=(t:ℂ)*(A⁻¹*hi x t*(x.c+w)):=by simp [z,along];ring
  change normSq (herm z (1,0))/sizeSq z=1-t^2*(normSq (A⁻¹*hi x t*(x.c+w))/sizeSq z)
  have b:sizeSq z=normSq z.1+t^2*normSq (A⁻¹*hi x t*(x.c+w)):=by rw [sizeSq,m,normSq_mul,normSq_ofReal];ring
  simp only [herm,mul_one,mul_zero,add_zero,normSq_conj]
  have zn:sizeSq z≠0:=p.ne'
  calc _ = (sizeSq z-t^2*normSq (A⁻¹*hi x t*(x.c+w)))/sizeSq z:=by congr 1;linarith only [b]
       _ = _:=by rw [sub_div,div_self zn];ring

def coupledAction(n:ℕ)(A B:ℂ)(a:A≠0)(b:B≠0)(X Y:Jet)(w:ℂ)(t:ℝ):ℝ:=
  (n:ℝ)/2*Real.log (lorentzRatio (frame A a X t) (frame B b Y t) (1,(t:ℂ)*w) (1,0) (reverseRay (1,0)))
theorem coupled_second(n:ℕ){A B:ℂ}(a:A≠0)(b:B≠0)(X Y:Jet)(w:ℂ):
  HasDerivAt (deriv (coupledAction n A B a b X Y w)) (-(n:ℝ)*(endDrop A X w 0+endDrop B Y w 0)) 0:=by
  let x:=endDrop A X w;let y:=endDrop B Y w;let c:ℝ:=(n:ℝ)/2
  have sx:ContDiff ℝ 2 x:=end_smooth a X w;have sy:ContDiff ℝ 2 y:=end_smooth b Y w
  have eq1:coupledAction n A B a b X Y w =ᶠ[𝓝 0] (fun t=>c*(peak x t+peak y t)):=by
    filter_upwards [peak_ne sx,peak_ne sy] with t l r
    have TX:transport (frame A a X t) (1,(t:ℂ)*w)=along A X w t 0 0:=by simpa using true_transport a X w t 0 0
    have TY:transport (frame B b Y t) (1,(t:ℂ)*w)=along B Y w t 0 0:=by simpa using true_transport b Y w t 0 0
    change _=c*(Real.log (1-t^2*x t)+Real.log (1-t^2*y t))
    rw [coupledAction,lorentzRatio,wedgeRatio,reverse_of_anti,TX,TY,end_exact a,end_exact b,Real.log_mul l r]
  have eq2:deriv (fun t=>c*(peak x t+peak y t)) =ᶠ[𝓝 0] (fun t=>c*(deriv (peak x) t+deriv (peak y) t)):=by
    filter_upwards [peak_ne sx,peak_ne sy] with t l r
    have E:=(peak_first sx t l).add (peak_first sy t r)
    rw [(peak_first sx t l).deriv,(peak_first sy t r).deriv]
    exact (E.const_mul c).deriv
  apply (((peak_second sx).add (peak_second sy)).const_mul c).congr_of_eventuallyEq (eq1.deriv.trans eq2) |>.congr_deriv
  dsimp [x,y,c];ring

theorem zero_drop{A:ℂ}(a:A≠0)(X:Jet)(w:ℂ):endDrop A X w 0=0 ↔ X.c+w=0:=by
  simp [endDrop,along,a,Complex.normSq_eq_zero,(normSq_pos.mpr a).ne',sizeSq]
theorem drop_nonneg(A:ℂ)(X:Jet)(w:ℂ):0≤endDrop A X w 0:=div_nonneg (normSq_nonneg _) (sizeSq_nonneg _)
theorem real_null {n:ℕ}(N:0<n){A B:ℂ}(a:A≠0)(b:B≠0)(X Y:Jet)(w:ℂ):
  deriv (deriv (coupledAction n A B a b X Y w)) 0=0 ↔ X.c+w=0 ∧ Y.c+w=0:=by
  rw [(coupled_second n a b X Y w).deriv,mul_eq_zero,neg_eq_zero,
    or_iff_right (Nat.cast_ne_zero.mpr N.ne'),add_eq_zero_iff_of_nonneg (drop_nonneg ..) (drop_nonneg ..),
    zero_drop a,zero_drop b]

#print axioms coupled_second
#print axioms real_null
end
end LQG.SpinFoam.GroupHessian
