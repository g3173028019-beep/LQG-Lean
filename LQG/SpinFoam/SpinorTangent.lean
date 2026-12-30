import LQG.SpinFoam.CoherentWave
import Mathlib.Analysis.Complex.RealDeriv

/-! First variations of the Hermitian quantities on an actual real spinor
line. The normalized covector H=⟨z,w⟩/‖z‖² retains its imaginary part.
These are not independent abstract phase/slopes assigned to the vertex. -/
namespace LQG.SpinFoam
open Complex
open scoped ComplexConjugate
noncomputable section

def spinLine (z w : Spinor) (s : ℝ) : Spinor := (z.1+(s:ℂ)*w.1,z.2+(s:ℂ)*w.2)
def covSlope (z w : Spinor) : ℂ := herm z w/(sizeSq z:ℝ)

@[simp] theorem spinLine_zero (z w : Spinor) : spinLine z w 0=z := by simp [spinLine]
theorem herm_self_size (z : Spinor) : herm z z=(sizeSq z:ℝ) := by
  simp [herm,sizeSq,normSq_eq_conj_mul_self]

theorem spinLine_herm_left (z w xi : Spinor) (s : ℝ) :
    herm (spinLine z w s) xi=herm z xi+(s:ℂ)*herm w xi := by
  simp [herm,spinLine]
  ring

theorem spinLine_herm_right (z w xi : Spinor) (s : ℝ) :
    herm xi (spinLine z w s)=herm xi z+(s:ℂ)*herm xi w := by
  simp [herm,spinLine]
  ring

theorem spinLine_quadratic (z w : Spinor) (s : ℝ) :
    sizeSq (spinLine z w s)=sizeSq z+(2*(herm z w).re)*s+sizeSq w*s^2 := by
  simp only [sizeSq,spinLine,herm,normSq_apply,add_re,add_im,mul_re,mul_im,conj_re,conj_im,ofReal_re,ofReal_im]
  ring

theorem spinLine_size_deriv (z w : Spinor) :
    HasDerivAt (fun s => sizeSq (spinLine z w s)) (2*(herm z w).re) 0 := by
  simp_rw [spinLine_quadratic]
  convert ((hasDerivAt_const 0 (sizeSq z)).add ((hasDerivAt_id' (0:ℝ)).const_mul (2*(herm z w).re))).add
    ((hasDerivAt_pow 2 (0:ℝ)).const_mul (sizeSq w)) using 1 <;> simp

theorem spinLine_left_deriv (z w xi : Spinor) :
    HasDerivAt (fun s => herm (spinLine z w s) xi) (herm w xi) 0 := by
  simp_rw [spinLine_herm_left]
  simpa using ((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const (herm w xi)).const_add (herm z xi)

theorem spinLine_right_deriv (z w xi : Spinor) :
    HasDerivAt (fun s => herm xi (spinLine z w s)) (herm xi w) 0 := by
  simp_rw [spinLine_herm_right]
  simpa using ((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const (herm xi w)).const_add (herm xi z)

theorem slope_real_mul {z : Spinor} (hz : z≠(0,0)) (w : Spinor) :
    (covSlope z w).re*sizeSq z=(herm z w).re := by
  simp [covSlope,div_ofReal_re,(sizeSq_pos hz).ne']

theorem left_aligned_slope {z xi : Spinor} (w : Spinor) (hz : z≠(0,0)) (h : ∃ c, xi=scale c z) :
    herm w xi=conj (covSlope z w)*herm z xi := by
  obtain ⟨c,rfl⟩ := h
  have hn : (sizeSq z:ℂ) ≠ 0 := by exact_mod_cast (sizeSq_pos hz).ne'
  rw [herm_scale_right,herm_scale_right,herm_self_size,covSlope,map_div₀,conj_ofReal,←herm_swap]
  field_simp

theorem right_aligned_slope {z xi : Spinor} (w : Spinor) (hz : z≠(0,0)) (h : ∃ c, xi=scale c z) :
    herm xi w=covSlope z w*herm xi z := by
  obtain ⟨c,rfl⟩ := h
  have hn : (sizeSq z:ℂ) ≠ 0 := by exact_mod_cast (sizeSq_pos hz).ne'
  rw [herm_scale_left,herm_scale_left,herm_self_size,covSlope]
  field_simp

theorem slope_imaginary_variation (z w : Spinor) : covSlope z (scale I w)=I*covSlope z w := by
  rw [covSlope,covSlope,herm_scale_right]
  ring

#print axioms spinLine_size_deriv
#print axioms left_aligned_slope
#print axioms right_aligned_slope
end
end LQG.SpinFoam
