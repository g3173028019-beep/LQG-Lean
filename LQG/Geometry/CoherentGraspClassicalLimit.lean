import LQG.Geometry.CoherentNormalizedError

namespace LQG.Geometry.CoherentGraspClassicalLimit
noncomputable section
open Complex Filter
open scoped Topology
open LQG.Geometry.CoherentNormalizedError
open LQG.Geometry.CoherentSaddleTwoSided
open LQG.Geometry.CoherentSaddleRate (cap cap_nonneg)
open LQG.Geometry.CoherentErrorMoment (momentCap momentCap_nonneg)

def rateConstant : ℝ := 32*(cap+momentCap)/lowerConstant

theorem eventual_rate : ∃ N:ℕ,∀ n:ℕ,N≤ n→‖reduced (n+1)-(2/27:ℂ)‖≤ rateConstant/Real.sqrt (n:ℝ) := by
  obtain ⟨N,hN⟩:=eventual_two_sided
  refine ⟨max N 1,?_⟩
  intro n hn
  have hnN : N≤ n := (le_max_left _ _).trans hn
  have h0 : 0<n := (le_max_right N 1).trans hn
  have hnR : 0<(n:ℝ) := by exact_mod_cast h0
  have h1 : (1:ℝ)≤(n:ℝ) := by exact_mod_cast h0
  let s:=Real.sqrt (n:ℝ)
  let t:=Real.sqrt (n+1:ℝ)
  let p:=normSqPacket (n+1)
  have hs : 0<s := Real.sqrt_pos.mpr hnR
  have ht : 0≤ t := Real.sqrt_nonneg _
  have hp : 0<p := normPacket_pos _
  have hsq : s^2=(n:ℝ) := Real.sq_sqrt hnR.le
  have htq : t^2=(n+1:ℝ) := Real.sq_sqrt (by positivity)
  have hlo : lowerConstant/2≤ t^3*p := (hN n hnN).1
  have ht2 : t≤2*s := by
    apply (sq_le_sq₀ ht (by positivity)).mp
    rw [htq,mul_pow,hsq]
    linarith only [h1,hnR]
  have ht3 : t^3≤8*s^3 := by
    have h:=pow_le_pow_left₀ ht ht2 3
    convert h using 1
    ring
  have hInv : p⁻¹≤2*t^3/lowerConstant := by
    rw [←one_div]
    apply (div_le_iff₀ hp).mpr
    have h : lowerConstant≤2*t^3*p := by linarith only [hlo]
    calc
      1 = lowerConstant/lowerConstant := (div_self lowerConstant_pos.ne').symm
      _ ≤ (2*t^3*p)/lowerConstant := div_le_div_of_nonneg_right h lowerConstant_pos.le
      _ = _ := by ring
  have hC := add_nonneg cap_nonneg momentCap_nonneg
  rw [reduced_error,norm_div,Complex.norm_of_nonneg (normPacket_pos _).le]
  change ‖_‖/p≤ rateConstant/s
  rw [div_eq_mul_inv]
  calc
    _ ≤ 2*((cap+momentCap)/(n:ℝ)^2)*p⁻¹ := mul_le_mul_of_nonneg_right (delta_integral_bound h0) (inv_nonneg.mpr hp.le)
    _ ≤ 2*((cap+momentCap)/(n:ℝ)^2)*(2*t^3/lowerConstant) := mul_le_mul_of_nonneg_left hInv (by positivity)
    _ ≤ 2*((cap+momentCap)/(n:ℝ)^2)*(16*s^3/lowerConstant) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_right _ lowerConstant_pos.le
      linarith only [ht3]
    _ = _ := by unfold rateConstant;rw [←hsq];field_simp [hs.ne',lowerConstant_pos.ne'];ring

theorem reduced_limit : Tendsto (fun n:ℕ=>reduced (n+1)) atTop (𝓝 (2/27:ℂ)) := by
  obtain ⟨N,h⟩:=eventual_rate
  apply tendsto_iff_norm_sub_tendsto_zero.2
  apply squeeze_zero' (Eventually.of_forall (fun n:ℕ=>norm_nonneg (reduced (n+1)-(2/27:ℂ)))) _
    (show Tendsto (fun n:ℕ=>rateConstant/Real.sqrt (n:ℝ)) atTop (𝓝 0) from by
      simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using ((tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul rateConstant))
  filter_upwards [eventually_ge_atTop N] with n hn
  exact h n hn

theorem physical_grasp_limit : Tendsto (fun n:ℕ=>normRead (n+1)/(((n:ℂ)+1)/2)^3) atTop (𝓝 (16/27:ℂ)) := by
  have h : (fun n:ℕ=>normRead (n+1)/(((n:ℂ)+1)/2)^3)=fun n:ℕ=>(8:ℂ)*reduced (n+1) := by
    funext n
    unfold reduced
    push_cast
    rw [div_pow,div_div_eq_mul_div]
    norm_num
    ring
  rw [h]
  convert reduced_limit.const_mul (8:ℂ) using 1
  norm_num

#print axioms eventual_rate
#print axioms reduced_limit
#print axioms physical_grasp_limit
end
end LQG.Geometry.CoherentGraspClassicalLimit
