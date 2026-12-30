import LQG.SpinFoam.RepairScreenedWalk
import LQG.SpinFoam.RepairScreenedPhysicalMaximum
import LQG.SpinFoam.RepairGreenAllRanks
namespace LQG.SpinFoam.Magnetic
open Complex Matrix MeasureTheory Filter Finset Set LightlikePort
open scoped InnerProductSpace ComplexConjugate ENNReal Topology
noncomputable section
set_option maxHeartbeats 150000

theorem screened_physical_max(n:ℕ)(γ a C:ℝ)(ha:1<a)(hC:0≤C)
    (split:∀v:L2C,‖v‖=1→∃w:L2C,‖w‖=1∧
      screenForm n γ a v≤C*screenEnergy n γ 1 v+screenForm n γ a w*(1-screenEnergy n γ 1 v))
    (v:L2C)(hv:‖v‖=1):screenForm n γ a v≤C:=
  screened_physical_max_from_walk n γ a C ha hC split 
    (fun b hab w=>screenWalk_combined n γ a b ha hab w) v hv

/-- The full unrestricted original positive Green expectation on
every actual principal carrier vector, from the screened resolvent
and the actual minimal magnetic bound. -/
theorem actual_full_green_unit(n:ℕ)(γ:ℝ)
    (split:∀a:ℝ,1<a→∀v:L2C,‖v‖=1→∃w:L2C,‖w‖=1∧
      screenForm n γ a v≤greenMinimalScalar γ n*screenEnergy n γ 1 v+
        screenForm n γ a w*(1-screenEnergy n γ 1 v))
    (v:L2C)(hv:‖v‖=1):
    (∫⁻G:Frame,ENNReal.ofReal (screenWeight 1 G*screenEnergy n γ G v) ∂screenHaar)≤
      ENNReal.ofReal ((33+16*Real.log ((n:ℝ)+1))/((n:ℝ)+1)):=by
  let C:ℝ:=(33+16*Real.log ((n:ℝ)+1))/((n:ℝ)+1)
  have hC:0≤C:=by unfold C;have h:=Real.log_nonneg (show (1:ℝ)≤(n:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) n]);positivity
  apply screen_full_green_bound_from_screened
  intro a ha
  apply screened_physical_max n γ a C ha hC _ v hv
  intro w hw
  obtain ⟨u,hu,hs⟩:=split a ha w hw
  exact ⟨u,hu,hs.trans (add_le_add (mul_le_mul_of_nonneg_right (green_minimal_bound γ n)
    (screenEnergy_nonneg n γ 1 w)) le_rfl)⟩


/-- Scaling from the actual unit sphere to every original physical test.
The full positive Haar form is bounded without an assumed form domain. -/
theorem actual_full_green_any(n:ℕ)(γ:ℝ)
    (split:∀a:ℝ,1<a→∀v:L2C,‖v‖=1→∃w:L2C,‖w‖=1∧
      screenForm n γ a v≤greenMinimalScalar γ n*screenEnergy n γ 1 v+
        screenForm n γ a w*(1-screenEnergy n γ 1 v))
    (v:L2C):
    (∫⁻G:Frame,ENNReal.ofReal (screenWeight 1 G*screenEnergy n γ G v) ∂screenHaar)≤
      ENNReal.ofReal (((33+16*Real.log ((n:ℝ)+1))/((n:ℝ)+1))*‖v‖^2):=by
  let C:ℝ:=(33+16*Real.log ((n:ℝ)+1))/((n:ℝ)+1)
  by_cases hv:v=0
  · subst v
    simp [screenEnergy]
  · let w:L2C:=((‖v‖:ℂ)⁻¹)•v
    have hnorm:‖v‖≠0:=norm_ne_zero_iff.mpr hv
    have hw:‖w‖=1:=by
      unfold w
      rw [norm_smul,norm_inv,norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ hnorm]
    have hvw:v=(‖v‖:ℂ)•w:=by
      unfold w
      rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast hnorm),one_smul]
    have hC:0≤C:=by unfold C;have h:=Real.log_nonneg (show (1:ℝ)≤(n:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) n]);positivity
    have hu:=actual_full_green_unit n γ split w hw
    have e(G:Frame):screenEnergy n γ G v=‖v‖^2*screenEnergy n γ G w:=by
      conv_lhs => rw [hvw]
      rw [screenEnergy_smul,norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    simp_rw [e,mul_left_comm (screenWeight 1 _),ENNReal.ofReal_mul (sq_nonneg ‖v‖)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc
      _≤ENNReal.ofReal (‖v‖^2)*ENNReal.ofReal C:=by gcongr
      _=_:=by rw [←ENNReal.ofReal_mul (sq_nonneg ‖v‖),mul_comm]

#print axioms actual_full_green_any
#print axioms screened_physical_max
#print axioms actual_full_green_unit
end
end LQG.SpinFoam.Magnetic
