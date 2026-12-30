import LQG.SpinFoam.RepairScreenedForm
import LQG.SpinFoam.RepairScreenedHaar
import LQG.SpinFoam.RepairScreenedGroupConvolution
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Actual screened sesquilinear form of the original plane projectors,
bounded before the unscreened Green limit. No assumed compact
diagonalization: the compact covariance follows from true Haar. -/
namespace LQG.SpinFoam.Magnetic
open Complex Matrix MeasureTheory Filter Finset LightlikePort
open scoped InnerProductSpace ComplexConjugate ENNReal
noncomputable section
set_option maxHeartbeats 250000

def screenCrossAt(n:ℕ)(γ:ℝ)(G:Frame)(v w:L2C):ℂ :=
  ∑ k:MagIx n,star (⟪translatedMagnetic n γ G k,v⟫_ℂ)*⟪translatedMagnetic n γ G k,w⟫_ℂ

def screenCross(n:ℕ)(γ a:ℝ)(v w:L2C):ℂ :=
  ∫G:Frame,(screenWeight a G:ℂ)*screenCrossAt n γ G v w ∂screenHaar

lemma screenCrossAt_norm_bound(n:ℕ)(γ:ℝ)(G:Frame)(v w:L2C):
    ‖screenCrossAt n γ G v w‖≤((n:ℝ)+1)*‖v‖*‖w‖:=by
  unfold screenCrossAt
  calc
    _≤∑k:MagIx n,‖star (⟪translatedMagnetic n γ G k,v⟫_ℂ)*⟪translatedMagnetic n γ G k,w⟫_ℂ‖:=
      norm_sum_le _ _
    _≤∑_k:MagIx n,‖v‖*‖w‖:=by
      apply Finset.sum_le_sum
      intro k _
      have h:‖translatedMagnetic n γ G k‖=1:=(translatedMagnetic_orthonormal n γ G).norm_eq_one k
      rw [norm_mul,norm_star]
      exact mul_le_mul (by simpa [h] using norm_inner_le_norm (translatedMagnetic n γ G k) v)
        (by simpa [h] using norm_inner_le_norm (translatedMagnetic n γ G k) w) (norm_nonneg _) (norm_nonneg _)
    _=_:=by simp [mul_assoc]

lemma screenCross_integrable(n:ℕ)(γ a:ℝ)(ha:1<a)(v w:L2C):
    Integrable (fun G:Frame=>(screenWeight a G:ℂ)*screenCrossAt n γ G v w) screenHaar:=by
  apply ((screenWeight_integrable a ha).mul_const (((n:ℝ)+1)*‖v‖*‖w‖)).mono'
  · apply Measurable.aestronglyMeasurable
    apply ((Complex.continuous_ofReal.measurable.comp (screenWeight_measurable a))).mul
    unfold screenCrossAt
    exact Finset.measurable_sum _ fun k _=>(Complex.continuous_conj.measurable.comp
      (screen_coefficient_meas n γ k v)).mul (screen_coefficient_meas n γ k w)
  · apply Eventually.of_forall
    intro G
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (screenWeight_nonneg a G)]
    exact mul_le_mul_of_nonneg_left (screenCrossAt_norm_bound n γ G v w) (screenWeight_nonneg a G)

lemma screenCross_norm(n:ℕ)(γ a:ℝ)(ha:1<a)(v w:L2C):
    ‖screenCross n γ a v w‖≤(1/(a^2-1)*((n:ℝ)+1)*‖v‖)*‖w‖:=by
  unfold screenCross
  have h:=norm_integral_le_of_norm_le ((screenWeight_integrable a ha).mul_const (((n:ℝ)+1)*‖v‖*‖w‖))
    (Eventually.of_forall fun G:Frame=>show ‖(screenWeight a G:ℂ)*screenCrossAt n γ G v w‖≤
      screenWeight a G*(((n:ℝ)+1)*‖v‖*‖w‖) by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (screenWeight_nonneg a G)]
        exact mul_le_mul_of_nonneg_left (screenCrossAt_norm_bound n γ G v w) (screenWeight_nonneg a G))
  rw [integral_mul_const,actual_screen_mass a ha] at h
  convert h using 1 <;> ring

lemma screenCross_add_right(n:ℕ)(γ a:ℝ)(ha:1<a)(v w z:L2C):
    screenCross n γ a v (w+z)=screenCross n γ a v w+screenCross n γ a v z:=by
  have e(G:Frame):screenCrossAt n γ G v (w+z)=screenCrossAt n γ G v w+screenCrossAt n γ G v z:=by
    unfold screenCrossAt
    simp_rw [inner_add_right,mul_add,sum_add_distrib]
  unfold screenCross
  simp_rw [e,mul_add]
  exact integral_add (screenCross_integrable n γ a ha v w) (screenCross_integrable n γ a ha v z)

lemma screenCross_add_left(n:ℕ)(γ a:ℝ)(ha:1<a)(v w z:L2C):
    screenCross n γ a (v+w) z=screenCross n γ a v z+screenCross n γ a w z:=by
  have e(G:Frame):screenCrossAt n γ G (v+w) z=screenCrossAt n γ G v z+screenCrossAt n γ G w z:=by
    unfold screenCrossAt
    simp only [inner_add_right,star_add,add_mul,sum_add_distrib]
  unfold screenCross
  simp_rw [e,mul_add]
  exact integral_add (screenCross_integrable n γ a ha v z) (screenCross_integrable n γ a ha w z)

lemma screenCross_smul_right(n:ℕ)(γ a:ℝ)(v w:L2C)(c:ℂ):
    screenCross n γ a v (c•w)=c*screenCross n γ a v w:=by
  unfold screenCross screenCrossAt
  simp_rw [inner_smul_right,←mul_left_comm c,←Finset.mul_sum]
  have H(G:Frame):(screenWeight a G:ℂ)*(c*∑k:MagIx n,
      star (⟪translatedMagnetic n γ G k,v⟫_ℂ)*⟪translatedMagnetic n γ G k,w⟫_ℂ)=
      c*((screenWeight a G:ℂ)*∑k:MagIx n,
      star (⟪translatedMagnetic n γ G k,v⟫_ℂ)*⟪translatedMagnetic n γ G k,w⟫_ℂ):=by ring
  simp_rw [H,integral_const_mul]

lemma screenCross_smul_left(n:ℕ)(γ a:ℝ)(v w:L2C)(c:ℂ):
    screenCross n γ a (c•v) w=star c*screenCross n γ a v w:=by
  unfold screenCross screenCrossAt
  simp only [inner_smul_right,star_mul]
  have e(G:Frame)(k:MagIx n):star (⟪translatedMagnetic n γ G k,v⟫_ℂ)*star c*
      ⟪translatedMagnetic n γ G k,w⟫_ℂ=star c*(star (⟪translatedMagnetic n γ G k,v⟫_ℂ)*
      ⟪translatedMagnetic n γ G k,w⟫_ℂ):=by ring
  simp_rw [e,←Finset.mul_sum]
  have H(G:Frame):(screenWeight a G:ℂ)*(star c*∑k:MagIx n,
      star (⟪translatedMagnetic n γ G k,v⟫_ℂ)*⟪translatedMagnetic n γ G k,w⟫_ℂ)=
      star c*((screenWeight a G:ℂ)*∑k:MagIx n,
      star (⟪translatedMagnetic n γ G k,v⟫_ℂ)*⟪translatedMagnetic n γ G k,w⟫_ℂ):=by ring
  simp_rw [H,integral_const_mul]

def screenCrossRight(n:ℕ)(γ a:ℝ)(ha:1<a)(v:L2C):L2C→L[ℂ]ℂ:=by
  let L:L2C→ₗ[ℂ]ℂ:={
    toFun:=fun w=>screenCross n γ a v w
    map_add':=screenCross_add_right n γ a ha v
    map_smul':=fun c w=>screenCross_smul_right n γ a v w c}
  exact L.mkContinuous _ (screenCross_norm n γ a ha v)

def screenCrossLeft(n:ℕ)(γ a:ℝ)(ha:1<a)(w:L2C):L2C→ₛₗ[starRingEnd ℂ]ℂ where
  toFun v:=screenCross n γ a v w
  map_add' v z:=screenCross_add_left n γ a ha v z w
  map_smul' c v:=screenCross_smul_left n γ a v w c

lemma screenCross_diag(n:ℕ)(γ a:ℝ)(v:L2C):
    screenCross n γ a v v=(screenForm n γ a v:ℂ):=by
  unfold screenCross screenForm
  have e(G:Frame):screenCrossAt n γ G v v=(screenEnergy n γ G v:ℂ):=by
    unfold screenCrossAt screenEnergy
    simp_rw [Complex.star_def,←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,Complex.ofReal_sum]
  simp_rw [e,←Complex.ofReal_mul,integral_complex_ofReal]

lemma screenCross_star(n:ℕ)(γ a:ℝ)(ha:1<a)(v w:L2C):
    star (screenCross n γ a v w)=screenCross n γ a w v:=by
  unfold screenCross
  change conj (∫G:Frame,(screenWeight a G:ℂ)*screenCrossAt n γ G v w ∂screenHaar)=_
  rw [←integral_conj]
  apply integral_congr_ae
  filter_upwards with G
  unfold screenCrossAt
  simp only [RCLike.conjLIE_apply,map_mul,Complex.conj_ofReal,map_sum,Complex.star_def,Complex.conj_conj]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma screenCrossAt_covariant(n:ℕ)(γ:ℝ)(G X:Frame)(v w:L2C):
    screenCrossAt n γ X (screenU n γ G⁻¹ v) (screenU n γ G⁻¹ w)=screenCrossAt n γ (G*X) v w:=by
  unfold screenCrossAt
  apply Finset.sum_congr rfl
  intro k _
  rw [←screenU_inner n γ G,screenU_inv,←screenU_inner n γ G (translatedMagnetic n γ X k),screenU_inv]
  change star (⟪screenU n γ G (screenU n γ X (minimalMagnetic n (γ*((n:ℝ)/2)) k)),v⟫_ℂ)*
    ⟪screenU n γ G (screenU n γ X (minimalMagnetic n (γ*((n:ℝ)/2)) k)),w⟫_ℂ=_
  rw [←screenU_mul]
  rfl

/-- True compact invariance of the original screened sesquilinear form. -/
theorem actual_screenCross_K (n:ℕ)(γ a:ℝ)(U:LightlikePort.SU2compact)(v w:L2C):
    screenCross n γ a (screenU n γ (LQG.SpinFoam.Edge.embed U) v)
      (screenU n γ (LQG.SpinFoam.Edge.embed U) w)=screenCross n γ a v w:=by
  unfold screenCross
  have e(G:Frame):screenCrossAt n γ G (screenU n γ (LQG.SpinFoam.Edge.embed U) v)
      (screenU n γ (LQG.SpinFoam.Edge.embed U) w)=
      screenCrossAt n γ ((LQG.SpinFoam.Edge.embed U)⁻¹*G) v w:=by
    simpa using screenCrossAt_covariant n γ (LQG.SpinFoam.Edge.embed U)⁻¹ G v w
  simp_rw [e]
  have ht(G:Frame):screenWeight a G=screenWeight a ((LQG.SpinFoam.Edge.embed U)⁻¹*G):=by
    change screenWeight a G=screenWeight a ((SL2C.ofSU2 U)⁻¹*G)
    rw [←map_inv,screenWeight_left]
  calc
    _=∫G:Frame,(screenWeight a ((LQG.SpinFoam.Edge.embed U)⁻¹*G):ℂ)*
        screenCrossAt n γ ((LQG.SpinFoam.Edge.embed U)⁻¹*G) v w ∂screenHaar:=by
      apply integral_congr_ae
      filter_upwards with G
      rw [←ht G]
    _=_:=integral_mul_left_eq_self (μ:=screenHaar) (fun G:Frame=>(screenWeight a G:ℂ)*screenCrossAt n γ G v w)
      ((LQG.SpinFoam.Edge.embed U)⁻¹)

#print axioms screenCross_norm
#print axioms screenCross_diag
#print axioms actual_screenCross_K
end
end LQG.SpinFoam.Magnetic
