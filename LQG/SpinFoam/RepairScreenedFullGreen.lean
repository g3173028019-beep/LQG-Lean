import LQG.SpinFoam.RepairScreenedProjectionRadial
import LQG.SpinFoam.RepairScreenedEndpoint
import LQG.SpinFoam.RepairScreenedCrossSplit
import LQG.SpinFoam.RepairScreenedGreenIntegral
namespace LQG.SpinFoam.Magnetic
open Complex Matrix MeasureTheory Filter Finset Set LightlikePort
open scoped InnerProductSpace ComplexConjugate ENNReal Topology
noncomputable section
set_option maxHeartbeats 150000

/-- The exact screened minimal block bound and physical projection
orthogonality reduce the direct split to the actual zero cross term.
The latter is established by the full compact K Schur decomposition. -/
theorem screened_physical_split_from_zero(n:ℕ)(γ a:ℝ)(ha:1<a)
    (v:L2C)(hv:‖v‖=1)
    (hcross:screenForm n γ a v=
       screenForm n γ a (screenP n γ v)+screenForm n γ a (v-screenP n γ v)):
    ∃w:L2C,‖w‖=1∧screenForm n γ a v≤greenMinimalScalar γ n*screenEnergy n γ 1 v+
        screenForm n γ a w*(1-screenEnergy n γ 1 v):=by
  let r:=v-screenP n γ v
  have hp:=screenForm_projection_bound n γ a ha v
  have hr:=screenP_remainder_norm_sq n γ v hv
  change ‖r‖^2=1-screenEnergy n γ 1 v at hr
  have hsplit: screenForm n γ a v=screenForm n γ a (screenP n γ v)+screenForm n γ a r:=hcross
  by_cases h0:r=0
  · have h1:1-screenEnergy n γ 1 v=0:=by rw [←hr,h0,norm_zero,zero_pow];norm_num
    refine ⟨v,hv,?_⟩
    rw [hsplit,h0,h1,mul_zero,add_zero]
    have hz:screenForm n γ a 0=0:=by simp [screenForm,screenEnergy]
    rw [hz,add_zero]
    exact hp
  · let w:L2C:=((‖r‖:ℂ)⁻¹)•r
    have hn:‖r‖≠0:=norm_ne_zero_iff.mpr h0
    have hw:‖w‖=1:=by
      unfold w
      rw [norm_smul,norm_inv,norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ hn]
    have hwr:r=(‖r‖:ℂ)•w:=by
      unfold w
      rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast hn),one_smul]
    have he:screenForm n γ a r=screenForm n γ a w*(1-screenEnergy n γ 1 v):=by
      conv_lhs => rw [hwr]
      rw [screenForm_smul,norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),hr,mul_comm]
    refine ⟨w,hw,?_⟩
    rw [hsplit,he]
    exact add_le_add hp le_rfl


theorem actual_screened_physical_split(n:ℕ)(γ a:ℝ)(ha:1<a)(v:L2C)(hv:‖v‖=1):
    ∃w:L2C,‖w‖=1∧screenForm n γ a v≤greenMinimalScalar γ n*screenEnergy n γ 1 v+
        screenForm n γ a w*(1-screenEnergy n γ 1 v):=
  screened_physical_split_from_zero n γ a ha v hv (screenForm_projection_split_eq n γ a ha v)

/-- The full original unrestricted principal-carrier Green estimate.
Every premise of the direct positive resolvent proof is now realized
by the original representation, actual normalized Haar measure and
true minimal-K projector; no assumed form-domain or spectral gap. -/
theorem actual_full_Green(n:ℕ)(γ:ℝ)(v:L2C):
    (∫⁻G:Frame,ENNReal.ofReal (screenWeight 1 G*screenEnergy n γ G v) ∂screenHaar)≤
      ENNReal.ofReal (fullGreenConstant n*‖v‖^2):=
  actual_full_green_any n γ (actual_screened_physical_split n γ) v

theorem actual_centered_Green(n:ℕ)(γ:ℝ)(B:Frame)(v:L2C):
    Integrable (fun X:Frame=>screenWeight 1 (B⁻¹*X)*screenEnergy n γ X v) screenHaar ∧
      (∫X:Frame,screenWeight 1 (B⁻¹*X)*screenEnergy n γ X v ∂screenHaar)≤
        fullGreenConstant n*‖v‖^2:=
  fullGreen_integral_from_bound n γ B v (actual_full_Green n γ)

theorem actual_source_short_Green(n:ℕ)(γ:ℝ)(B:Frame)(v:L2C):
    (∫⁻X in {X:Frame|0<screenRadius (B⁻¹*X)∧screenRadius (B⁻¹*X)≤1},
       ENNReal.ofReal (LQG.SpinFoam.Edge.sourceSphericalWeight (screenRadius (B⁻¹*X)/2)*
        screenEnergy n γ X v) ∂screenHaar)≤
      ENNReal.ofReal ((64*(1+Real.cosh 1)*Real.exp 1)*fullGreenConstant n*‖v‖^2):=
  actual_short_source_frame n γ B v (actual_full_Green n γ)

#print axioms actual_full_Green
#print axioms actual_centered_Green
#print axioms actual_source_short_Green
#print axioms screened_physical_split_from_zero
end
end LQG.SpinFoam.Magnetic
