import LQG.SpinFoam.MelonEigenlineCoordinates

/-! Quantitative physical loss of the reduced return. Its unsquared
modulus loss is comparable, with universal constants, to the sum of the
two normalized endpoint determinant squares. This separates radial
attenuation from the oscillatory phase; no assumption of positive
off-diagonal physical amplitudes is made. -/
namespace LQG.SpinFoam.Melon
open Complex
open scoped ComplexConjugate
noncomputable section

def normalizedDefect (u v : Spinor) : ℝ :=
  normSq (areaDet u v)/(sizeSq u*sizeSq v)

lemma areaDet_scale_pair (a b : ℂ) (u v : Spinor) :
    areaDet (scale a u) (scale b v)=a*b*areaDet u v := by
  unfold areaDet scale
  ring

lemma normalized_defect_scale (a b : ℂ) (ha : a≠0) (hb : b≠0)
    (u v : Spinor) :
    normalizedDefect (scale a u) (scale b v)=normalizedDefect u v := by
  rw [normalizedDefect,normalizedDefect,areaDet_scale_pair,normSq_mul,normSq_mul,
    sizeSq_scale,sizeSq_scale]
  have H : normSq a*sizeSq u*(normSq b*sizeSq v)=
      (normSq a*normSq b)*(sizeSq u*sizeSq v) := by ring
  rw [H]
  exact mul_div_mul_left _ _ (mul_pos (normSq_pos.mpr ha) (normSq_pos.mpr hb)).ne'

lemma normalized_det_unit (u v : Spinor) :
    normSq (areaDet (unitRay u) (unitRay v))=normalizedDefect u v := by
  unfold unitRay normalizedDefect
  rw [areaDet_scale_pair,normSq_mul,normSq_mul,normSq_ofReal,normSq_ofReal,
    ←sq,←sq,inv_pow,inv_pow,Real.sq_sqrt (sizeSq_nonneg _),Real.sq_sqrt (sizeSq_nonneg _)]
  rw [←mul_inv,div_eq_mul_inv,mul_comm]

lemma normalized_overlap_complement (u v : Spinor) (hu : u≠(0,0)) (hv : v≠(0,0)) :
    normSq (herm (unitRay u) (unitRay v)) + normalizedDefect u v=1 := by
  have H := lagrange (unitRay u) (unitRay v)
  rw [unitRay_norm hu,unitRay_norm hv,mul_one,normalized_det_unit] at H
  exact H

lemma normalized_defect_nonneg (u v : Spinor) :
    0≤normalizedDefect u v :=
  div_nonneg (normSq_nonneg _) (mul_nonneg (sizeSq_nonneg _) (sizeSq_nonneg _))

lemma normalized_defect_le_one (u v : Spinor) (hu : u≠(0,0)) (hv : v≠(0,0)) :
    normalizedDefect u v≤1 := by
  linarith [normalized_overlap_complement u v hu hv,
    normSq_nonneg (herm (unitRay u) (unitRay v))]

def faceDefect (x : XY) (e : Internal) (s : Bool) : ℝ :=
  normalizedDefect (endpoint x.2 e s) (endpoint x.1 e s)

lemma overlap_defect_complement (x : XY) (e : Internal) (s : Bool) :
    normSq (physicalOverlap x e s)+faceDefect x e s=1 := by
  have H := normalized_overlap_complement (endpoint x.2 e s) (endpoint x.1 e s)
    (endpoint_not_zero ..) (endpoint_not_zero ..)
  cases s
  · simpa [faceDefect,physicalOverlap,nodeRay] using H
  · simpa [faceDefect,physicalOverlap,nodeRay,reverse_overlap,normSq_conj] using H

theorem exact_return_loss_sq (γ : ℝ) (x : XY) (e : Internal) :
    1-‖returnPhase γ x e‖^2 =
      faceDefect x e false+faceDefect x e true-
      faceDefect x e false*faceDefect x e true := by
  have hf := overlap_defect_complement x e false
  have hb := overlap_defect_complement x e true
  simp only [returnPhase,relativeBoost,norm_mul,norm_conj,boost_unit,one_mul,mul_pow]
  rw [←normSq_eq_norm_sq,←normSq_eq_norm_sq]
  have F : normSq (physicalOverlap x e false)=1-faceDefect x e false := by linarith
  have B : normSq (physicalOverlap x e true)=1-faceDefect x e true := by linarith
  rw [F,B]
  ring

lemma elementary_loss_bounds (r f b : ℝ)
    (hr0 : 0≤r) (hr1 : r≤1) (hf0 : 0≤f) (hf1 : f≤1)
    (hb0 : 0≤b) (hb1 : b≤1) (h : 1-r^2=f+b-f*b) :
    (f+b)/4≤1-r ∧ 1-r≤f+b := by
  have L : f*b≤f := by nlinarith [mul_nonneg hf0 (sub_nonneg.mpr hb1)]
  have M : f*b≤b := by nlinarith [mul_nonneg hb0 (sub_nonneg.mpr hf1)]
  have N : (f+b)/2≤1-r^2 := by linarith
  have P : 1-r^2≤2*(1-r) := by nlinarith [sq_nonneg (1-r)]
  have Q : 1-r≤1-r^2 := by nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hr1)]
  constructor <;> nlinarith [mul_nonneg hf0 hb0]

theorem return_loss_comparable (γ : ℝ) (x : XY) (e : Internal) :
    (faceDefect x e false+faceDefect x e true)/4≤1-‖returnPhase γ x e‖ ∧
      1-‖returnPhase γ x e‖≤faceDefect x e false+faceDefect x e true := by
  apply elementary_loss_bounds _ _ _ (norm_nonneg _) (return_contraction γ x e)
  · exact normalized_defect_nonneg ..
  · exact normalized_defect_le_one _ _ (endpoint_not_zero ..) (endpoint_not_zero ..)
  · exact normalized_defect_nonneg ..
  · exact normalized_defect_le_one _ _ (endpoint_not_zero ..) (endpoint_not_zero ..)
  · exact exact_return_loss_sq γ x e

/-- No denominator vanishes on a compact frame/projective patch with
positive bounded endpoint norms. This estimate is conditional on the
provided *local* bound, not a bound uniform in unbounded Lorentz frames. -/
theorem return_loss_raw_det_lower (γ : ℝ) (x : XY) (e : Internal) (M : ℝ)
    (hM : 0<M)
    (hbound : ∀ s:Bool,sizeSq (endpoint x.2 e s)*sizeSq (endpoint x.1 e s)≤M) :
    (normSq (areaDet (endpoint x.2 e false) (endpoint x.1 e false))+
      normSq (areaDet (endpoint x.2 e true) (endpoint x.1 e true)))/(4*M)≤
      1-‖returnPhase γ x e‖ := by
  have H(s:Bool) :
      normSq (areaDet (endpoint x.2 e s) (endpoint x.1 e s))/M ≤ faceDefect x e s := by
    unfold faceDefect normalizedDefect
    exact div_le_div_of_nonneg_left (normSq_nonneg _)
      (mul_pos (sizeSq_pos (endpoint_not_zero ..)) (sizeSq_pos (endpoint_not_zero ..)))
      (hbound s)
  have E := (return_loss_comparable γ x e).1
  rw [mul_comm (4:ℝ) M,←div_div,add_div]
  linarith [H false,H true]

#print axioms exact_return_loss_sq
#print axioms return_loss_comparable
#print axioms return_loss_raw_det_lower
end
end LQG.SpinFoam.Melon
