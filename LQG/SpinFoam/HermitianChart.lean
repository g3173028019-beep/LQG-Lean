import LQG.SpinFoam.BoostMeasure
import LQG.SpinFoam.LorentzTransport
import Mathlib.MeasureTheory.Group.Integral

/-! General-frame CP¹ reduction. The squared length is the actual Hermitian
quadratic of an SL(2,C) frame. Complete the square on the affine spinor chart;
a single inverse-square Hermitian factor integrates to π/det(H). -/
namespace LQG.SpinFoam
open Complex MeasureTheory Set Filter
open scoped ComplexConjugate Topology
noncomputable section

structure HermForm where
  aa : ℝ
  bb : ℂ
  cc : ℝ

def HermForm.det (h : HermForm) : ℝ := h.aa*h.cc - normSq h.bb
def HermForm.chartQ (h : HermForm) (u : ℂ) : ℝ :=
  h.aa + 2*(h.bb*u).re + h.cc*normSq u

def fromFrame (X : Frame) : HermForm where
  aa := normSq (X.val 0 0)+normSq (X.val 0 1)
  bb := X.val 0 0 * conj (X.val 1 0) + X.val 0 1 * conj (X.val 1 1)
  cc := normSq (X.val 1 0)+normSq (X.val 1 1)

theorem frame_length_form (X : Frame) (u : ℂ) :
    sizeSq (transport X (chart u)) = (fromFrame X).chartQ u := by
  simp only [sizeSq,transport,chart,mul_one,HermForm.chartQ,fromFrame,normSq_apply,
    add_re,add_im,mul_re,mul_im,conj_re,conj_im]
  ring

theorem frame_form_det (X : Frame) : (fromFrame X).det = 1 := by
  let u : Spinor := (X.val 1 0,X.val 1 1)
  let v : Spinor := (X.val 0 0,X.val 0 1)
  have d : areaDet u v = -1 := by
    have h := (Matrix.det_fin_two X.val).symm.trans X.property
    unfold areaDet u v
    linear_combination -h
  have b : (fromFrame X).bb = herm u v := by
    simp only [fromFrame,herm,u,v]; ring
  unfold HermForm.det
  rw [b]
  have H := lagrange u v
  rw [d,normSq_neg,normSq_one] at H
  change sizeSq v * sizeSq u - normSq (herm u v) = _
  linarith

theorem frame_form_cc_pos (X : Frame) : 0 < (fromFrame X).cc := by
  have h := frame_form_det X
  have hc : 0 ≤ (fromFrame X).cc := add_nonneg (normSq_nonneg _) (normSq_nonneg _)
  by_contra hn
  have hz := le_antisymm (not_lt.mp hn) hc
  unfold HermForm.det at h
  rw [hz,mul_zero] at h
  linarith [normSq_nonneg (fromFrame X).bb]

theorem complete_Hermitian_square (H : HermForm) (hc : H.cc ≠ 0) (z : ℂ) :
    H.chartQ z = H.cc * (normSq (z + conj H.bb/(H.cc:ℂ)) + H.det/(H.cc^2)) := by
  have hz : normSq (z + conj H.bb/(H.cc:ℂ)) =
      normSq z + normSq H.bb / H.cc^2 + 2*(H.bb*z).re/H.cc := by
    rw [normSq_add,normSq_div,normSq_conj,normSq_ofReal,←sq,map_div₀,conj_ofReal,conj_conj,
      ← mul_div_assoc]
    rw [mul_comm z H.bb]
    rw [Complex.div_ofReal_re]
    ring
  rw [hz]
  unfold HermForm.chartQ HermForm.det
  field_simp
  ring

private theorem radial_shift_integral {a : ℝ} (ha : 0<a) :
    (∫ t in Ioi (0:ℝ), ((t+a)^2)⁻¹) = a⁻¹ := by
  let F := fun t:ℝ=> -(t+a)⁻¹
  have d (t : ℝ) (ht : t ∈ Ici (0:ℝ)) : HasDerivAt F (((t+a)^2)⁻¹) t := by
    have ht' : (0:ℝ) ≤ t := ht
    have dh := ((hasDerivAt_id t).add_const a).inv (by dsimp; positivity)
    convert dh.neg using 1
    · rfl
    · simp [div_eq_mul_inv]
  have hlim : Tendsto F atTop (𝓝 0) := by
    have den : Tendsto (fun t:ℝ=>t+a) atTop atTop := tendsto_atTop_add_const_right atTop a tendsto_id
    simpa [F] using den.inv_tendsto_atTop.neg
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' d (fun _ _ => inv_nonneg.mpr (sq_nonneg _)) hlim]
  simp [F]

theorem hermitian_chart_mass (H : HermForm) (hc : 0 < H.cc) (hd : 0 < H.det) :
    (∫ u : ℂ, (H.chartQ u ^ 2)⁻¹) = Real.pi / H.det := by
  let c := conj H.bb/(H.cc:ℂ)
  let a := H.det/H.cc^2
  have ha : 0<a := div_pos hd (sq_pos_of_pos hc)
  have he (u : ℂ) : (H.chartQ u ^ 2)⁻¹ = (H.cc^2)⁻¹ * (((‖u+c‖^2+a)^2)⁻¹) := by
    rw [complete_Hermitian_square H hc.ne' u,mul_pow,mul_inv, normSq_eq_norm_sq]
  simp_rw [he]
  rw [integral_const_mul,integral_add_right_eq_self (fun u:ℂ=>((‖u‖^2+a)^2)⁻¹) c,
    complex_normSq_radial (fun t=>((t+a)^2)⁻¹),radial_shift_integral ha]
  unfold a
  field_simp

#print axioms frame_form_det
#print axioms complete_Hermitian_square
#print axioms hermitian_chart_mass
end
end LQG.SpinFoam
