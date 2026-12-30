import LQG.SpinFoam.RepairScreenedFormDefs
import LQG.SpinFoam.RepairScreenedMass
namespace LQG.SpinFoam.Magnetic
open Complex Matrix MeasureTheory Filter Finset Set LightlikePort
open scoped InnerProductSpace ComplexConjugate ENNReal Topology
noncomputable section
set_option maxHeartbeats 150000

lemma screenForm_integrable(n:ℕ)(γ a:ℝ)(ha:1<a)(v:L2C):
    Integrable (fun G:Frame=>screenWeight a G*screenEnergy n γ G v) screenHaar:=by
  apply ((screenWeight_integrable a ha).mul_const (‖v‖^2)).mono'
  · exact ((screenWeight_measurable a).mul (screenEnergy_meas n γ v)).aestronglyMeasurable
  · apply Eventually.of_forall
    intro G
    rw [Real.norm_of_nonneg (mul_nonneg (screened_weight_nonneg a G) (screenEnergy_nonneg n γ G v))]
    exact mul_le_mul_of_nonneg_left (screenEnergy_bound n γ G v) (screened_weight_nonneg a G)

lemma screenForm_upper(n:ℕ)(γ a:ℝ)(ha:1<a)(v:L2C):
    screenForm n γ a v≤‖v‖^2/(a^2-1):=by
  unfold screenForm
  have h:=integral_mono (screenForm_integrable n γ a ha v)
    ((screenWeight_integrable a ha).mul_const (‖v‖^2))
    (fun G=>mul_le_mul_of_nonneg_left (screenEnergy_bound n γ G v) (screened_weight_nonneg a G))
  rw [integral_mul_const,actual_screen_mass a ha] at h
  convert h using 1 <;> ring

lemma screenForm_lintegral(n:ℕ)(γ a:ℝ)(ha:1<a)(v:L2C):
    ENNReal.ofReal (screenForm n γ a v)=
      ∫⁻G:Frame,ENNReal.ofReal (screenWeight a G*screenEnergy n γ G v) ∂screenHaar:=by
  unfold screenForm
  exact ofReal_integral_eq_lintegral_ofReal (screenForm_integrable n γ a ha v)
    (Eventually.of_forall fun G=>mul_nonneg (screened_weight_nonneg a G) (screenEnergy_nonneg n γ G v))

/-- Actual nonnegative unscreened full Green energy is the monotone
limit of the screened physical group forms. No domain or derivative
hypothesis and no unverified integrability at screening a=1. -/
theorem screen_full_green_lintegral(n:ℕ)(γ:ℝ)(v:L2C):
    (∫⁻G:Frame,ENNReal.ofReal (screenWeight 1 G*screenEnergy n γ G v) ∂screenHaar)=
      ⨆k:ℕ,ENNReal.ofReal (screenForm n γ (screenA k) v):=by
  let q(k:ℕ)(G:Frame):ℝ≥0∞:=ENNReal.ofReal (screenWeight (screenA k) G*screenEnergy n γ G v)
  have hM:Monotone q:=by
    intro i j hij G
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (screenWeight_antitone G (screenA_antitone hij)) (screenEnergy_nonneg n γ G v))
  have hm(k:ℕ):Measurable (q k):=ENNReal.measurable_ofReal.comp
      ((screenWeight_measurable _).mul (screenEnergy_meas n γ v))
  have hlim(G:Frame):Tendsto (fun k=>q k G) atTop
      (𝓝 (ENNReal.ofReal (screenWeight 1 G*screenEnergy n γ G v))):=by
    have hc:Continuous (fun a:ℝ=>screenWeight a G*screenEnergy n γ G v):=by
      unfold screenWeight screenY
      fun_prop
    exact (ENNReal.continuous_ofReal.comp hc).continuousAt.tendsto.comp screenA_tendsto
  have hi(G:Frame): (⨆k,q k G)=ENNReal.ofReal (screenWeight 1 G*screenEnergy n γ G v):=
    iSup_eq_of_tendsto (fun i j hij=>hM hij G) (hlim G)
  rw [show (fun G:Frame=>ENNReal.ofReal (screenWeight 1 G*screenEnergy n γ G v))=
    (fun G:Frame=>⨆k,q k G) from funext (fun G=>(hi G).symm),lintegral_iSup hm hM]
  exact congrArg iSup (funext fun k=>(screenForm_lintegral n γ (screenA k) (screenA_gt k) v).symm)

theorem screen_full_green_bound_from_screened(n:ℕ)(γ C:ℝ)(v:L2C)
    (h:∀a:ℝ,1<a→screenForm n γ a v≤C):
    (∫⁻G:Frame,ENNReal.ofReal (screenWeight 1 G*screenEnergy n γ G v) ∂screenHaar)≤ENNReal.ofReal C:=by
  rw [screen_full_green_lintegral]
  exact iSup_le fun k=>ENNReal.ofReal_le_ofReal (h _ (screenA_gt k))

#print axioms screenForm_upper
#print axioms screen_full_green_lintegral
end
end LQG.SpinFoam.Magnetic
