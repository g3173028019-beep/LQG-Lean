import LQG.SpinFoam.WedgeGroupCurvature

/-! On the real Hessian's null cone the CP¹ tangent exactly cancels the
common lower shear. The mixed CP¹/group *phase* Hessian still measures
the difference of upper shears, even at γ=0. This is a derivative of
the original coherent Lorentzian kernel on actual SL₂(C) curves. -/
namespace LQG.SpinFoam.GroupHessian
open Complex Filter
open scoped Topology ComplexConjugate
noncomputable section

def pairKernel(n:ℕ)(p:ℝ)(A B:ℂ)(X Y:Jet)(w η:ℂ)(t s:ℝ):ℂ:=
  coherentKernel n p (along A X w t s η) (along B Y w t s η) (1,0) (reverseRay (1,0))
def probePhase(n:ℕ)(p:ℝ)(A B:ℂ)(X Y:Jet)(w η:ℂ)(t:ℝ):ℝ:=
  ((deriv (pairKernel n p A B X Y w η t) 0)/pairKernel n p A B X Y w η t 0).im
def shear(X Y:Jet)(η:ℂ)(t:ℝ):ℂ:=(t:ℂ)*(Y.b*hi Y t^2-X.b*hi X t^2)*η

theorem axis_cov {v:ℂ}(hp:v≠0)(q:Spinor):covSlope (v,0) q=q.1/v:=by
  simp only [covSlope,sizeSq,normSq_zero,add_zero,herm,map_zero,zero_mul,Complex.normSq_eq_conj_mul_self]
  field_simp [hp,show conj v≠0 by simpa using hp]

theorem end_cov{A:ℂ}(a:A≠0)(X:Jet)(w η:ℂ)(t:ℝ)(low:X.c+w=0):
  covSlope (along A X w t 0 η) (probe A X η t)=(t:ℂ)*X.b*hi X t^2*η:=by
  have nz:A*h X t≠0:=mul_ne_zero a (Complex.exp_ne_zero _)
  rw [aligned_axis _ _ _ _ _ low,axis_cov nz,div_eq_iff nz]
  dsimp [probe];linear_combination -(A*(t:ℂ)*X.b*hi X t*η)*(h_hi X t)

theorem phase_on_cone(n:ℕ)(p:ℝ){A B:ℂ}(a:A≠0)(b:B≠0)(X Y:Jet)(w η:ℂ)(t:ℝ)(l:X.c+w=0)(r:Y.c+w=0):
    probePhase (n+1) p A B X Y w η t=spinPhaseSlope (n+1) p (shear X Y η t):=by
  let U:=along A X w t 0 η;let V:=along B Y w t 0 η
  have u:U≠(0,0):=by rw [show U=(A*h X t,0) from aligned_axis _ _ _ _ _ l];simp [h,a]
  have v:V≠(0,0):=by rw [show V=(B*h Y t,0) from aligned_axis _ _ _ _ _ r];simp [h,b]
  have ua:∃c,(1,0)=scale c U:=by refine ⟨(A*h X t)⁻¹,?_⟩;simp [U,aligned_axis A X w t η l,scale,a,h];field_simp
  have va:∃c,antipode (reverseRay (1,0))=scale c V:=by refine ⟨(B*h Y t)⁻¹,?_⟩;simp [V,aligned_axis B Y w t η r,scale,b,h,reverse_of_anti];field_simp
  have k:pairKernel (n+1) p A B X Y w η t 0≠0:=by
    have Q:=coherentKernel_normSq (n+1) p U V (1,0) (reverseRay (1,0))
    have R:wedgeRatio U V (1,0) (reverseRay (1,0))=1:=(wedgeRatio_eq_one u v (by simp [sizeSq]) (by simp [reverseRay,sizeSq])).mpr ⟨ua,va⟩
    change normSq (pairKernel (n+1) p A B X Y w η t 0)=_ at Q;rw [R,one_pow] at Q
    intro z;simp [z] at Q
  have D:=full_wedge_tangent n p (probe A X η t) (probe B Y η t) u v ua va
  have g:(pairKernel (n+1) p A B X Y w η t)=
      (fun s=>coherentKernel (n+1) p (spinLine U (probe A X η t) s) (spinLine V (probe B Y η t) s) (1,0) (reverseRay (1,0))):=by
    funext s;unfold pairKernel;rw [same_spinor A X w t s η,same_spinor B Y w t s η]
  have F:=D.deriv;rw [←g] at F;unfold probePhase;rw [F]
  change ((pairKernel (n+1) p A B X Y w η t 0*(I*↑(spinPhaseSlope (n+1) p (covSlope V (probe B Y η t)-covSlope U (probe A X η t)))))/pairKernel (n+1) p A B X Y w η t 0).im=_
  rw [mul_div_cancel_left₀ _ k]
  simp only [Complex.mul_im,I_re,I_im,zero_mul,one_mul,zero_add,ofReal_re]
  congr 1;dsimp [U,V];rw [end_cov a _ _ _ _ l,end_cov b _ _ _ _ r];unfold shear;ring

theorem shear_deriv(X Y:Jet)(η:ℂ):HasDerivAt (shear X Y η) ((Y.b-X.b)*η) 0:=by
  have T:=Complex.ofRealCLM.hasDerivAt (x:=(0:ℝ))
  have F(Z:Jet):HasDerivAt (hi Z) (-Z.a) 0:=by unfold hi;simpa using! (T.mul_const Z.a).neg.cexp
  have Q:=(T.fun_mul (((F Y).fun_pow 2).const_mul Y.b |>.fun_sub (((F X).fun_pow 2).const_mul X.b))).mul_const η
  unfold shear;simpa using! Q

theorem mixed_slope(n:ℕ)(p:ℝ){A B:ℂ}(a:A≠0)(b:B≠0)(X Y:Jet)(w η:ℂ)(l:X.c+w=0)(r:Y.c+w=0):
   deriv (probePhase (n+1) p A B X Y w η) 0=spinPhaseSlope (n+1) p ((Y.b-X.b)*η):=by
  have d:=shear_deriv X Y η
  have R:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 d;have I':=Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 d
  rw [show probePhase (n+1) p A B X Y w η=(fun t=>spinPhaseSlope (n+1) p (shear X Y η t)) from funext (fun t=>phase_on_cone n p a b X Y w η t l r)]
  exact ((I'.const_mul ((n+1:ℕ):ℝ)).fun_add (R.const_mul (2*p))).deriv

theorem wedge_hessian_null(n:ℕ)(p:ℝ){A B:ℂ}(a:A≠0)(b:B≠0)(X Y:Jet)(w:ℂ):
  (deriv (deriv (coupledAction (n+1) A B a b X Y w)) 0=0 ∧
    deriv (probePhase (n+1) p A B X Y w 1) 0=0 ∧ deriv (probePhase (n+1) p A B X Y w I) 0=0) ↔
    X.c+w=0 ∧ Y.c+w=0 ∧ X.b=Y.b:=by
  rw [real_null (Nat.succ_pos _) a b]
  constructor
  · rintro ⟨⟨l,r⟩,u,v⟩;rw [mixed_slope n p a b _ _ _ _ l r,mul_one] at u
    rw [mixed_slope n p a b _ _ _ _ l r,mul_comm _ I] at v
    exact ⟨l,r,(sub_eq_zero.mp (phase_tests_separate n p _ u v)).symm⟩
  · rintro ⟨l,r,e⟩;refine ⟨⟨l,r⟩,?_⟩
    rw [mixed_slope n p a b _ _ _ _ l r,mixed_slope n p a b _ _ _ _ l r,e,sub_self];simp [spinPhaseSlope]

#print axioms phase_on_cone
#print axioms wedge_hessian_null
end
end LQG.SpinFoam.GroupHessian
