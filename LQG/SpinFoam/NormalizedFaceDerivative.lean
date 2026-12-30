import LQG.SpinFoam.NormalizedAngularExterior
import LQG.SpinFoam.SaturatedGradientIdentity

/-! The compactified mismatch is bounded by a true projective derivative,
uniformly in the two noncompact SL₂(C) frames, on the face saturation
locus. There is no condition-number loss: all frame growth cancels
against the two independent projective normalizations. -/
namespace LQG.SpinFoam.AngularTriangle.Projective
open Complex Matrix GroupHessian Laplace
open scoped ComplexConjugate
noncomputable section
def N(X:Frame):Mat2:=Matrix.of (normalized X)
def col(A:Mat2)(k:Fin 2):Spinor:=(A 0 k,A 1 k)
theorem wedge_col(A B:Mat2)(k:Fin 2):wedge A B k=areaDet (col A k) (col B k):=rfl
theorem col_mul(A B:Mat2)(k:Fin 2):col (A*B) k=act A (col B k):=by apply Prod.ext <;>simp [col,act,Matrix.mul_apply,Fin.sum_univ_two]
theorem normalized_action(X:Frame)(w:Spinor):act (N X) w=scale (‖entries X‖:ℂ)⁻¹ (act X.val w):=by apply Prod.ext <;>simp [N,normalized,entries,act,scale] <;>ring
theorem unitcols{ξ:Spinor}(h:sizeSq ξ=1):col (unitAxes ξ h).val 0=ξ ∧ col (unitAxes ξ h).val 1=antipode ξ:=by
  constructor <;>apply Prod.ext <;>simp [col,unitAxes,alignBasis,antipode]
theorem entry_bound(X:Frame)(r c:Fin 2):‖X.val r c‖≤‖entries X‖:=(norm_le_pi_norm (entries X r) c).trans (norm_le_pi_norm (entries X) r)
theorem transported_bound(X:Frame){z:Spinor}(uz:sizeSq z=1):sizeSq (transport X z)≤4*‖entries X‖^2:=by
  have e:=frame_growth X z;rw [uz,mul_one] at e;apply e.trans
  have w(r c:Fin 2):normSq (X.val r c)≤‖entries X‖^2:=by rw [normSq_eq_norm_sq];gcongr;exact entry_bound X r c
  simp only [columnBound,act,sizeSq,mul_one,mul_zero,zero_add,add_zero]
  linarith [w 0 0,w 0 1,w 1 0,w 1 1]
theorem normalized_face{X Y:Frame}{z ξ η:Spinor}(uz:sizeSq z=1)(ux:sizeSq ξ=1)(uy:sizeSq η=1)(s:lorentzRatio X Y z ξ η=1):
    let A:=N X*(unitAxes ξ ux).val
    let B:=N Y*(unitAxes (antipode η) ((sizeSq_antipode η).trans uy)).val
    ‖wedge A B 0‖≤4*‖tangentGap X Y z (antipode z)‖ ∧ wedge A B 1=0:=by
  dsimp only
  have hh:=paired_gradient uz ux uy s
  have Xb:=transported_bound X uz;have Yb:=transported_bound Y uz
  have xp:0<‖entries X‖:=norm_pos_iff.mpr (entries_nz X)
  have yp:0<‖entries Y‖:=norm_pos_iff.mpr (entries_nz Y)
  have b:‖areaDet (act X.val ξ) (act Y.val (antipode η))‖≤4*‖entries X‖*‖entries Y‖*‖tangentGap X Y z (antipode z)‖:=by
    have e:=hh.1;simp only [normSq_eq_norm_sq] at e
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [e]
    calc _ ≤ (4*‖entries X‖^2)*(4*‖entries Y‖^2)*‖tangentGap X Y z (antipode z)‖^2:=by
               gcongr <;>exact sizeSq_nonneg _
         _ = _:=by ring
  constructor
  · rw [wedge_col,col_mul,col_mul,(unitcols ux).1,(unitcols ((sizeSq_antipode η).trans uy)).1,normalized_action,normalized_action,area_scale,norm_mul,norm_mul,norm_inv,norm_inv]
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg xp.le,abs_of_nonneg yp.le]
    calc _ ≤ (‖entries X‖⁻¹*‖entries Y‖⁻¹)*(4*‖entries X‖*‖entries Y‖*‖tangentGap X Y z (antipode z)‖):=by gcongr
         _ = _:=by field_simp
  · rw [wedge_col,col_mul,col_mul,(unitcols ux).2,(unitcols ((sizeSq_antipode η).trans uy)).2,normalized_action,normalized_action,area_scale,hh.2,mul_zero]
#print axioms normalized_face
end
end LQG.SpinFoam.AngularTriangle.Projective
