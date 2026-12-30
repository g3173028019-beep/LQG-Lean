import LQG.Continuum.EPRLNativeBivectorDerivative

/-! Exact native relative-Gram defect in the original coherent
normal chart. The scalar rapidity is the actual common CP1 norm
ratio. No diagonal relative boost or bivector matching is assumed:
the residual is explicitly linear in the actual dual-column gap. -/
namespace LQG.Continuum.EPRLNativeGramDefect
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeBivectorMatching
open Complex Matrix
open scoped ComplexConjugate Matrix
set_option maxHeartbeats 300000

lemma act_matrix_mul (A B : Mat2) (z : Spinor) :
    act (A*B) z=act A (act B z) := by
  apply Prod.ext <;> simp [act,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
lemma act_matrix_sub (A B : Mat2) (z : Spinor) :
    act (A-B) z=act A z-act B z := by
  apply Prod.ext <;> simp [act,Matrix.sub_apply] <;> ring
lemma act_spinor_sub (A : Mat2) (x y : Spinor) :
    act A (x-y)=act A x-act A y := by
  apply Prod.ext <;> simp [act] <;> ring

def relativeRatio (X Y : Frame) (z : Spinor) : ℝ :=
  sizeSq (transport Y z)/sizeSq (transport X z)
def eigenDefect (H : Mat2) (v : Spinor) (r : ℝ) : Spinor :=
  act H v-scale (r:ℂ) v

/-- Actual relative Gram eigenvector residual in terms of the original
shared ray's actual dual-column difference, before assuming
projective stationarity. -/
theorem actual_gram_eigen_defect (X Y : Frame) (z : Spinor) (hz : z≠(0,0)) :
    eigenDefect (boostGram (X⁻¹*Y)) (transport X z) (relativeRatio X Y z)=
      scale (-(sizeSq (transport Y z):ℂ))
        (act X⁻¹.val (dualSpinor X z-dualSpinor Y z)) := by
  have ha : (sizeSq (transport X z):ℂ)≠0 := by exact_mod_cast (sizeSq_pos (transport_ne_zero X hz)).ne'
  have hb : (sizeSq (transport Y z):ℂ)≠0 := by exact_mod_cast (sizeSq_pos (transport_ne_zero Y hz)).ne'
  have ht : transport (X⁻¹*Y) (transport X z)=transport Y z := by
    rw [←transport_mul_frame,mul_inv_cancel_left]
  rw [eigenDefect,boostGram_action,ht,relativeRatio,act_spinor_sub]
  unfold dualSpinor
  rw [act_scale,act_scale,←act_mul_frame,inv_mul_cancel]
  simp only [Matrix.SpecialLinearGroup.coe_one,unit_action]
  rw [←act_mul_frame]
  apply Prod.ext <;> simp only [scale,Prod.fst_sub,Prod.snd_sub,Complex.ofReal_inv,Complex.ofReal_div] <;>
    field_simp [ha,hb] <;> ring

def gramIdeal (H : Mat2) (v : Spinor) (r : ℝ) : Mat2 :=
  boostC r • (1:Mat2)+boostS r • blochMatrix v

def traceResid (H : Mat2) (v : Spinor) (r : ℝ) (e : Spinor) : ℂ :=
  -(herm v (act (H-(r:ℂ) • (1:Mat2)).adjugate e))/((r:ℂ)*(sizeSq v:ℂ))

/-- Exact trace residual through the actual eigenvector residual,
using only the determinant-one identity and the genuine adjugate. -/
theorem actual_trace_residual (H : Mat2) (hd : H.det=1) (v : Spinor)
    (hv:v≠(0,0)) (r : ℝ) (hr : 0<r) :
    H.trace-(r:ℂ)-(r:ℂ)⁻¹=traceResid H v r (eigenDefect H v r) := by
  let Q : Mat2 := H-(r:ℂ) • (1:Mat2)
  have hQ : act Q v=eigenDefect H v r := by
    unfold Q eigenDefect
    rw [act_matrix_sub]
    congr 1
    apply Prod.ext <;> simp [act,scale,Matrix.smul_apply] <;> ring
  have hact : act Q.adjugate (eigenDefect H v r)=scale Q.det v := by
    rw [←hQ,←act_matrix_mul,Matrix.adjugate_mul]
    apply Prod.ext <;> simp [act,scale,Matrix.smul_apply] <;> ring
  have hdet : Q.det=(r:ℂ)^2-H.trace*(r:ℂ)+1 := by
    unfold Q
    rw [Matrix.det_fin_two] at hd ⊢
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide:(0:Fin 2)≠1),Matrix.one_apply_ne (by decide:(1:Fin 2)≠0),
      one_mul,mul_zero,sub_zero,Matrix.trace_fin_two]
    linear_combination hd
  have hr' : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
  have hv' : (sizeSq v:ℂ)≠0 := by exact_mod_cast (sizeSq_pos hv).ne'
  unfold traceResid
  change _= -(herm v (act Q.adjugate (eigenDefect H v r)))/_
  rw [hact,herm_scale_right,herm_self_size,hdet]
  field_simp [hr',hv'] <;> ring

lemma cross_action (x y v : Spinor) :
    act (crossMatrix x y) v=scale (herm y v) x := by
  apply Prod.ext <;> simp [act,crossMatrix,scale,herm] <;> ring
lemma act_scaled_cross_sum (c : ℂ) (e f v w u : Spinor) :
    act (c • (crossMatrix e v+crossMatrix f w)) u=
      scale c (scale (herm v u) e+scale (herm w u) f) := by
  apply Prod.ext <;> simp [act,crossMatrix,scale,herm,Matrix.smul_apply] <;> ring

lemma ideal_actions (H : Mat2) (v : Spinor) (hv:v≠(0,0)) (r : ℝ) :
    act (gramIdeal H v r) v=scale (r:ℂ) v ∧
      act (gramIdeal H v r) (antipode v)=scale (r:ℂ)⁻¹ (antipode v) := by
  obtain ⟨h1,h2⟩ := bloch_basis_actions hv
  constructor
  · rw [gramIdeal,action_lin,unit_action,h1]
    apply Prod.ext <;> simp [scale,boostC,boostS] <;> ring
  · rw [gramIdeal,action_lin,unit_action,h2]
    apply Prod.ext <;> simp [scale,boostC,boostS] <;> ring

/-- Exact residual of the true diagonal-boost decomposition,
expressed entirely by the actual unsolved eigenvector residual.
When its first jet vanishes this matrix residual has zero first jet. -/
theorem actual_gram_residual_formula (H : Mat2) (hHerm:Hᴴ=H) (hd:H.det=1)
    (v : Spinor) (hv:v≠(0,0)) (r : ℝ) (hr:0<r) :
    let e:=eigenDefect H v r
    let f:=scale (traceResid H v r e) (antipode v)-antipode e
    H-gramIdeal H v r=(sizeSq v:ℂ)⁻¹ •
      (crossMatrix e v+crossMatrix f (antipode v)) := by
  let e:=eigenDefect H v r
  let f:=scale (traceResid H v r e) (antipode v)-antipode e
  change H-gramIdeal H v r=(sizeSq v:ℂ)⁻¹ • (crossMatrix e v+crossMatrix f (antipode v))
  obtain ⟨hi1,hi2⟩ := ideal_actions H v hv r
  have hs : (sizeSq v:ℂ)≠0 := by exact_mod_cast (sizeSq_pos hv).ne'
  have hperp : herm (antipode v) v=0 := by rw [herm_swap,ray_complement,map_zero]
  have he : act H v=e+scale (r:ℂ) v := by
    unfold e eigenDefect
    simp
  have htrace := actual_trace_residual H hd v hv r hr
  apply act_ext_basis hv
  · rw [act_matrix_sub,hi1,act_scaled_cross_sum,herm_self_size,hperp]
    change e=_
    apply Prod.ext <;> simp [scale,hs,←mul_assoc]
  · rw [act_matrix_sub,hi2,hermitian_antipode H hHerm,he,
      act_scaled_cross_sum,ray_complement,herm_self_size,sizeSq_antipode]
    have hf : scale H.trace (antipode v)-antipode (e+scale (r:ℂ) v)-
        scale (r:ℂ)⁻¹ (antipode v)=f := by
      unfold f
      rw [←htrace]
      apply Prod.ext <;> simp [scale,antipode,map_add,map_mul,Complex.conj_ofReal] <;> ring
    rw [hf]
    apply Prod.ext <;> simp [scale,hs,←mul_assoc]

#print axioms actual_gram_eigen_defect
#print axioms actual_trace_residual
#print axioms actual_gram_residual_formula
end
end LQG.Continuum.EPRLNativeGramDefect
