import LQG.Continuum.MatrixConjugacy
import LQG.Kinematics.AxisGroup

namespace LQG.Geometry.AxisSurjective
noncomputable section
open Matrix Complex
open LQG.Kinematics.Graph.SpinAxis
open LQG.Continuum.MatrixClass

theorem exists_axis_curve (g : Lightlike.SU2) :
    ∃ (N : Direction) (t : ℝ), g=curve N t := by
  obtain ⟨h,θ,h0,hπ,hg⟩ := exists_conj_torusExp_Icc g
  let a := g.val 0 0
  let b := g.val 0 1
  have hx : a.re=Real.cos θ := by
    change su2HalfTr g=Real.cos θ
    rw [hg,su2HalfTr_conj,su2HalfTr_torusExp]
  have hd := g.property.2
  change Matrix.det g.val = 1 at hd
  rw [Matrix.det_fin_two,su2_apply_one_one,su2_apply_one_zero] at hd
  change a*(starRingEnd ℂ a)-b*(-starRingEnd ℂ b)=1 at hd
  have hN : Complex.normSq a+Complex.normSq b=1 := by
    have hh := hd
    simp only [mul_neg,sub_neg_eq_add,Complex.mul_conj,←Complex.ofReal_add,Complex.ofReal_one] at hh
    exact_mod_cast hh
  have hrest : a.im^2+b.re^2+b.im^2=Real.sin θ^2 := by
    rw [Complex.normSq_apply,Complex.normSq_apply,hx] at hN
    nlinarith [Real.cos_sq_add_sin_sq θ]
  have hangle : 2*θ/2=θ := by ring
  have reconstruct (N : Direction) (hA : spinA N (2*θ)=a) (hB : spinB N (2*θ)=b) :
      g=curve N (2*θ) := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [curve,pairMat,hA,hB,a,b,su2_apply_one_one g,su2_apply_one_zero g,Complex.star_def]
  by_cases hs : Real.sin θ=0
  · rw [hs,zero_pow (by norm_num)] at hrest
    have ha0 : a.im=0 := by nlinarith [sq_nonneg b.re,sq_nonneg b.im]
    have hb0 : b.re=0 := by nlinarith [sq_nonneg a.im,sq_nonneg b.im]
    have hb1 : b.im=0 := by nlinarith [sq_nonneg a.im,sq_nonneg b.re]
    let N : Direction := ⟨0,0,1,by norm_num⟩
    refine ⟨N,2*θ,reconstruct N ?_ ?_⟩
    · apply Complex.ext <;> simp [spinA,N,hangle,hx,hs,ha0]
    · apply Complex.ext <;> simp [spinB,N,hangle,hs,hb0,hb1]
  · have hu : (b.re / Real.sin θ)^2 + (b.im / Real.sin θ)^2 +
        (a.im / Real.sin θ)^2=1 := by
      field_simp [hs]
      nlinarith [hrest]
    let N : Direction := ⟨b.re / Real.sin θ,b.im / Real.sin θ,a.im / Real.sin θ,hu⟩
    refine ⟨N,2*θ,reconstruct N ?_ ?_⟩
    · apply Complex.ext
      · simp [spinA,N,hangle,hx]
      · simp [spinA,N,hangle]; field_simp
    · apply Complex.ext <;> simp [spinB,N,hangle] <;> field_simp

#print axioms exists_axis_curve
end
end LQG.Geometry.AxisSurjective
