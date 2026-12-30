import LQG.SpinFoam.RepairActualGreenOriginBoostSkew
import Mathlib.MeasureTheory.Integral.Prod
namespace LQG.SpinFoam.Magnetic
open Complex Matrix MeasureTheory Filter Finset LightlikePort
open scoped InnerProductSpace ComplexConjugate ENNReal
noncomputable section
set_option maxHeartbeats 150000

def screenU(n:ℕ)(γ:ℝ)(G:Frame):L2C→L[ℂ]L2C:=
  principalSeries (n:ℤ) (γ*((n:ℝ)/2)) (mirrorFrame G)

lemma screenU_mul(n:ℕ)(γ:ℝ)(G X:Frame)(v:L2C):
    screenU n γ (G*X) v=screenU n γ G (screenU n γ X v):=by
  unfold screenU
  rw [mirrorFrame_mul,principalSeries_mul]
  rfl
lemma screenU_one(n:ℕ)(γ:ℝ)(v:L2C):screenU n γ 1 v=v:=by
  unfold screenU
  rw [mirrorFrame_one,principalSeries_one]
  rfl
lemma screenU_inner(n:ℕ)(γ:ℝ)(G:Frame)(v w:L2C):
    ⟪screenU n γ G v,screenU n γ G w⟫_ℂ=⟪v,w⟫_ℂ:=principalSeries_inner _ _ _ _ _
lemma screenU_norm(n:ℕ)(γ:ℝ)(G:Frame)(v:L2C):
    ‖screenU n γ G v‖=‖v‖:=principalSeries_norm _ _ _ _
lemma screenU_inv(n:ℕ)(γ:ℝ)(G:Frame)(v:L2C):
    screenU n γ G (screenU n γ G⁻¹ v)=v:=by
  rw [←screenU_mul,mul_inv_cancel,screenU_one]

def screenEnergy(n:ℕ)(γ:ℝ)(G:Frame)(v:L2C):ℝ:=
  ∑k:MagIx n,‖⟪translatedMagnetic n γ G k,v⟫_ℂ‖^2

lemma screenEnergy_nonneg(n:ℕ)(γ:ℝ)(G:Frame)(v:L2C):0≤screenEnergy n γ G v:=by unfold screenEnergy;positivity
lemma screenEnergy_bound(n:ℕ)(γ:ℝ)(G:Frame)(v:L2C):screenEnergy n γ G v≤‖v‖^2:=
  (translatedMagnetic_orthonormal n γ G).sum_inner_products_le v

lemma screenEnergy_covariant(n:ℕ)(γ:ℝ)(G X:Frame)(v:L2C):
    screenEnergy n γ X (screenU n γ G⁻¹ v)=screenEnergy n γ (G*X) v:=by
  unfold screenEnergy
  apply Finset.sum_congr rfl
  intro k _
  rw [←screenU_inner n γ G,screenU_inv]
  change ‖⟪screenU n γ G (screenU n γ X (minimalMagnetic n (γ*((n:ℝ)/2)) k)),v⟫_ℂ‖^2=_
  rw [←screenU_mul]
  rfl

lemma screenEnergy_smul(n:ℕ)(γ:ℝ)(G:Frame)(c:ℂ)(v:L2C):
    screenEnergy n γ G (c•v)=‖c‖^2*screenEnergy n γ G v:=by
  unfold screenEnergy
  simp_rw [inner_smul_right,norm_mul,mul_pow,←Finset.mul_sum]

/-- Actual measurable original principal coefficient on the full
noncompact group, with the normalized true magnetic input. An
arbitrary L² vector is represented by its measurable version,
not presumed pointwise continuous. -/
lemma screen_coefficient_meas(n:ℕ)(γ:ℝ)(k:MagIx n)(v:L2C):
    Measurable (fun G:Frame=>⟪translatedMagnetic n γ G k,v⟫_ℂ):=by
  let p:=γ*((n:ℝ)/2)
  let raw:ℂ→ℂ := fun z=>(chartMagNorm n k:ℂ)*chartMagRaw n p k z
  let vf:ℂ→ℂ := (Lp.aestronglyMeasurable v).mk v
  have hv:Measurable vf:=(Lp.aestronglyMeasurable v).stronglyMeasurable_mk.measurable
  have hae:v=ᵐ[volume] vf:=(Lp.aestronglyMeasurable v).ae_eq_mk
  have hr:Measurable raw:=(continuous_const.mul (chartMagRaw_cont n p k)).measurable
  have ha:∀G:Frame,translatedMagnetic n γ G k=ᵐ[volume] LightlikePort.act (n:ℤ) p (mirrorFrame G) raw:=by
    intro G
    let X:=mirrorFrame G
    have h:=ae_eq_comp_mob X (minimalMagnetic_ae n p k)
    unfold translatedMagnetic
    filter_upwards [coeFn_principalSeries (n:ℤ) p X (minimalMagnetic n p k),h] with z hz h2
    simp only [Function.comp_apply] at h2
    rw [hz]
    change mult (n:ℤ) p (den X z)*minimalMagnetic n p k (mob X z)=
      mult (n:ℤ) p (den X z)*raw (mob X z)
    rw [h2]
  let E:Frame × ℂ→ℂ:=fun x=>conj (LightlikePort.act (n:ℤ) p (mirrorFrame x.1) raw x.2)*vf x.2
  have hE:Measurable E:=by
    have hmir:Continuous mirrorFrame:=by
      apply continuous_induced_rng.mpr
      change Continuous (fun G:Frame=>(mirrorFrame G).val)
      unfold mirrorFrame
      apply continuous_matrix
      intro i j
      fin_cases i <;> fin_cases j <;> simp [SL2C.mk] <;> fun_prop
    let X:Frame × ℂ→Frame:=fun x=>mirrorFrame x.1
    have hX:Continuous X:=hmir.comp continuous_fst
    have hd:Continuous (fun x:Frame × ℂ=>den (X x) x.2):=by
      unfold den
      exact (((continuous_subtypeVal.comp hX).matrix_elem _ _).mul continuous_snd).add ((continuous_subtypeVal.comp hX).matrix_elem _ _)
    have hn:Continuous (fun x:Frame × ℂ=>num (X x) x.2):=by
      unfold num
      exact (((continuous_subtypeVal.comp hX).matrix_elem _ _).mul continuous_snd).add ((continuous_subtypeVal.comp hX).matrix_elem _ _)
    exact (Complex.continuous_conj.measurable.comp (((measurable_mult _ _).comp hd.measurable).mul (hr.comp (hn.measurable.div hd.measurable)))).mul (hv.comp measurable_snd)
  have H: (fun G:Frame=>⟪translatedMagnetic n γ G k,v⟫_ℂ)=fun G:Frame=>∫z:ℂ,E (G,z):=by
    funext G
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ha G,hae] with z hz hvz
    rw [hz,hvz,RCLike.inner_apply]
    unfold E
    exact mul_comm _ _
  rw [H]
  exact hE.stronglyMeasurable.integral_prod_right'.measurable

theorem screenEnergy_meas(n:ℕ)(γ:ℝ)(v:L2C):Measurable (fun G:Frame=>screenEnergy n γ G v):=by
  unfold screenEnergy
  exact Finset.measurable_sum _ (fun k _=>(screen_coefficient_meas n γ k v).norm.pow_const 2)

#print axioms screenEnergy_covariant
#print axioms screenEnergy_meas
end
end LQG.SpinFoam.Magnetic
