import LQG.SpinFoam.CoherentHomogeneity

/-! Identification of the native two-frame integral with an actual matrix
coefficient of the unitary principal series. This proves that unweighted
propagators depend only on X⁻¹Y, and makes global Lorentz gauge invariance a
theorem for the complex amplitude, not just for a radial bound. -/
namespace LQG.SpinFoam
open Complex Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section

theorem mirrorFrame_mul (X Y : Frame) : mirrorFrame (X*Y)=mirrorFrame X*mirrorFrame Y := by
  let m := fun M : Matrix (Fin 2) (Fin 2) ℂ => !![conj (M 1 1),conj (M 1 0);conj (M 0 1),conj (M 0 0)]
  apply Subtype.ext
  change m (X.val*Y.val) = m X.val*m Y.val
  ext i j; fin_cases i <;> fin_cases j <;> simp [m,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem mirrorFrame_one : mirrorFrame 1 = 1 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [mirrorFrame]

def lorentzMirror : Frame →* Frame where
  toFun := mirrorFrame
  map_one' := mirrorFrame_one
  map_mul' := mirrorFrame_mul

theorem vector_rotated_ae (n : ℕ) (p : ℝ) (xi : Spinor) (hx : sizeSq xi=1) (X : Frame) :
    (LightlikePort.principalSeries (n:ℤ) p (mirrorFrame X) (coherentVector n p xi hx) : LightlikePort.L2C) =ᵐ[volume]
      fun u => cohWave n p xi (transport X (chart u)) := by
  have hv := MemLp.coeFn_toLp (wave_memLp n p hx)
  have hm := LightlikePort.ae_eq_comp_mob (mirrorFrame X) hv
  filter_upwards [LightlikePort.coeFn_principalSeries (n:ℤ) p (mirrorFrame X) (coherentVector n p xi hx),
    hm, wave_action_ae n p xi X] with u hu hm hu'
  rw [hu,hu']
  change _ * (coherentVector n p xi hx) _ = _ * _
  exact congrArg (fun z => LightlikePort.mult ↑n p (LightlikePort.den (mirrorFrame X) u)*z) hm

/-- In these conventions the threshold k=j=n/2, p=γj is the *same* principal
series on both legs, not two different fitted operators. -/
theorem coherent_face_as_inner (n : ℕ) (γ : ℝ) (X Y : Frame) (xi eta : Spinor)
    (hx : sizeSq xi=1) (hy : sizeSq eta=1) :
    (∫ u, chartDensity γ n X Y xi eta u) =
      ⟪LightlikePort.principalSeries (n:ℤ) (γ*(n/2:ℝ)) (mirrorFrame X)
          (coherentVector n (γ*(n/2:ℝ)) xi hx),
       LightlikePort.principalSeries (n:ℤ) (γ*(n/2:ℝ)) (mirrorFrame Y)
          (coherentVector n (γ*(n/2:ℝ)) (antipode eta) ((sizeSq_antipode _).trans hy))⟫_ℂ := by
  let p := γ*((n:ℝ)/2)
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [vector_rotated_ae n p xi hx X, vector_rotated_ae n p (antipode eta)
    ((sizeSq_antipode _).trans hy) Y] with u h1 h2
  rw [h1,h2,RCLike.inner_apply,mul_comm]
  exact (cohWave_product n p xi eta (transport_ne_zero X (chart_ne u)) (transport_ne_zero Y (chart_ne u))).symm

theorem coherent_face_left_gauge (n : ℕ) (γ : ℝ) (W X Y : Frame) (xi eta : Spinor)
    (hx : sizeSq xi=1) (hy : sizeSq eta=1) :
    (∫ u, chartDensity γ n (W*X) (W*Y) xi eta u) = ∫ u, chartDensity γ n X Y xi eta u := by
  rw [coherent_face_as_inner _ _ _ _ _ _ hx hy,coherent_face_as_inner _ _ _ _ _ _ hx hy,
    mirrorFrame_mul,mirrorFrame_mul,LightlikePort.principalSeries_mul,LightlikePort.principalSeries_mul]
  exact LightlikePort.principalSeries_inner .. 

theorem coherent_face_relative (n : ℕ) (γ : ℝ) (X Y : Frame) (xi eta : Spinor)
    (hx : sizeSq xi=1) (hy : sizeSq eta=1) :
    (∫ u, chartDensity γ n X Y xi eta u) = ∫ u, chartDensity γ n 1 (X⁻¹*Y) xi eta u := by
  simpa using (coherent_face_left_gauge n γ X⁻¹ X Y xi eta hx hy).symm

#print axioms coherent_face_as_inner
#print axioms coherent_face_left_gauge
#print axioms coherent_face_relative
end
end LQG.SpinFoam
