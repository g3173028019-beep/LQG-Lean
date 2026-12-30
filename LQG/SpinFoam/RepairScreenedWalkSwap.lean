import LQG.SpinFoam.RepairScreenedForm
namespace LQG.SpinFoam.Magnetic
open Complex Matrix MeasureTheory Filter Finset Set LightlikePort
open scoped InnerProductSpace ComplexConjugate ENNReal Topology
noncomputable section
set_option maxHeartbeats 200000

local instance : screenHaar.IsMulLeftInvariant:=by unfold screenHaar;infer_instance
local instance : SFinite screenHaar:=by
  unfold screenHaar
  rw [←ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr (by positivity : ENNReal.ofReal (4*Real.pi^3)≠0)),Measure.coe_nnreal_smul]
  infer_instance

def screenWalk(n:ℕ)(γ a b:ℝ)(v:L2C):ℝ≥0∞:=
  ∫⁻G:Frame,ENNReal.ofReal (screenWeight b G)*
    (∫⁻X:Frame,ENNReal.ofReal (screenWeight a X*screenEnergy n γ (G*X) v) ∂screenHaar) ∂screenHaar

lemma screenWalk_state(n:ℕ)(γ a b:ℝ)(ha:1<a)(v:L2C):
    screenWalk n γ a b v=
      ∫⁻G:Frame,ENNReal.ofReal (screenWeight b G*screenForm n γ a (screenU n γ G⁻¹ v)) ∂screenHaar:=by
  unfold screenWalk
  apply lintegral_congr
  intro G
  simp_rw [←screenEnergy_covariant n γ G]
  rw [←screenForm_lintegral n γ a ha,←ENNReal.ofReal_mul (screened_weight_nonneg b G)]

lemma screenWalk_swap(n:ℕ)(γ a b:ℝ)(v:L2C):
    screenWalk n γ a b v=
      ∫⁻T:Frame,ENNReal.ofReal (screenEnergy n γ T v)*
        (∫⁻G:Frame,ENNReal.ofReal (screenWeight b G*screenWeight a (G⁻¹*T)) ∂screenHaar) ∂screenHaar:=by
  have hchange(G:Frame):
      (∫⁻X:Frame,ENNReal.ofReal (screenWeight a X*screenEnergy n γ (G*X) v) ∂screenHaar)=
      ∫⁻T:Frame,ENNReal.ofReal (screenWeight a (G⁻¹*T)*screenEnergy n γ T v) ∂screenHaar:=by
    have h:=lintegral_mul_left_eq_self (μ:=screenHaar)
      (fun T:Frame=>ENNReal.ofReal (screenWeight a (G⁻¹*T)*screenEnergy n γ T v)) G
    simpa [←mul_assoc] using h
  unfold screenWalk
  simp_rw [hchange]
  have hM:Measurable (Function.uncurry fun G:Frame=>fun T:Frame=>
      ENNReal.ofReal (screenEnergy n γ T v)*ENNReal.ofReal (screenWeight b G*screenWeight a (G⁻¹*T))):=
    (ENNReal.measurable_ofReal.comp ((screenEnergy_meas n γ v).comp measurable_snd)).mul
      (ENNReal.measurable_ofReal.comp
        (((screenWeight_measurable b).comp measurable_fst).mul
          ((screenWeight_measurable a).comp (measurable_fst.inv.mul measurable_snd))))
  calc
    _=∫⁻G:Frame,∫⁻T:Frame,ENNReal.ofReal (screenEnergy n γ T v)*
          ENNReal.ofReal (screenWeight b G*screenWeight a (G⁻¹*T)) ∂screenHaar ∂screenHaar:=by
      apply lintegral_congr
      intro G
      rw [←lintegral_const_mul']
      · apply lintegral_congr
        intro T
        rw [ENNReal.ofReal_mul (screened_weight_nonneg a _),
          ENNReal.ofReal_mul (screened_weight_nonneg b _)]
        ac_rfl
      · exact ENNReal.ofReal_ne_top
    _=_:=by
      rw [lintegral_lintegral_swap hM.aemeasurable]
      apply lintegral_congr
      intro T
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]


#print axioms screenWalk_swap
end
end LQG.SpinFoam.Magnetic
