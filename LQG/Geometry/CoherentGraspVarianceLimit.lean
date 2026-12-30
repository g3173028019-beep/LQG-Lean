import LQG.Geometry.CoherentSecondIntegralError
import LQG.Geometry.CoherentGraspClassicalLimit

namespace LQG.Geometry.CoherentGraspVarianceLimit
noncomputable section
open Matrix Complex Filter
open scoped Topology ComplexOrder
open LQG.Geometry.CoherentSecondIntegralError
open LQG.Geometry.CoherentSaddleTwoSided
open LQG.Geometry.CoherentProjectedSquare
open LQG.Geometry.CoherentNormalizedError (normRead reduced normPacket_pos)
open LQG.Geometry.CoherentGraspClassicalLimit (reduced_limit)
open LQG.Geometry.CoherentGraspTransition (Q)
open LQG.Geometry.CoherentProjectedIntegral (Q_herm)
open LQG.Geometry.CoherentAreaScale (normalized normalized_unit)

def secondRateConstant : ℝ := 16*secondCap/lowerConstant

theorem eventual_second_rate : ∃ N:ℕ,∀ n:ℕ,N≤ n→‖reduced2 (n+2)-(2/27:ℂ)^2‖≤ secondRateConstant/Real.sqrt (n:ℝ) := by
  obtain ⟨N,hN⟩:=eventual_two_sided
  refine ⟨max N 1,?_⟩
  intro n hn
  have hnN : N≤ n+1 := by omega
  have h0 : 0<n := (le_max_right N 1).trans hn
  have hnR : 0<(n:ℝ) := by exact_mod_cast h0
  have h1 : (1:ℝ)≤(n:ℝ) := by exact_mod_cast h0
  let s:=Real.sqrt (n:ℝ)
  let t:=Real.sqrt (n+2:ℝ)
  let p:=normSqPacket (n+2)
  have hs : 0<s := Real.sqrt_pos.mpr hnR
  have ht : 0≤ t := Real.sqrt_nonneg _
  have hp : 0<p := normPacket_pos _
  have hsq : s^2=(n:ℝ) := Real.sq_sqrt hnR.le
  have htq : t^2=(n+2:ℝ) := Real.sq_sqrt (by positivity)
  have hlo : lowerConstant/2≤ t^3*p := by
    have h := (hN (n+1) hnN).1
    change lowerConstant/2≤(Real.sqrt ((n:ℝ)+2))^3*normSqPacket (n+2)
    have he : ((n:ℝ)+1)+1 = (n:ℝ)+2 := by ring
    rw [Nat.cast_add,Nat.cast_one,he] at h
    exact h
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
  rw [reduced2_error,norm_div,Complex.norm_of_nonneg (normPacket_pos _).le]
  change ‖_‖/p≤ secondRateConstant/s
  rw [div_eq_mul_inv]
  calc
    _ ≤ (secondCap/(n:ℝ)^2)*p⁻¹ := mul_le_mul_of_nonneg_right (delta2_integral_bound h0) (inv_nonneg.mpr hp.le)
    _ ≤ (secondCap/(n:ℝ)^2)*(2*t^3/lowerConstant) := mul_le_mul_of_nonneg_left hInv (by positivity [secondCap_nonneg])
    _ ≤ (secondCap/(n:ℝ)^2)*(16*s^3/lowerConstant) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity [secondCap_nonneg])
      apply div_le_div_of_nonneg_right _ lowerConstant_pos.le
      linarith only [ht3]
    _ = _ := by unfold secondRateConstant;rw [←hsq];field_simp [hs.ne',lowerConstant_pos.ne'] <;> ring

theorem reduced_square_limit : Tendsto (fun n:ℕ=>reduced2 (n+2)) atTop (𝓝 ((2/27:ℂ)^2)) := by
  obtain ⟨N,h⟩:=eventual_second_rate
  apply tendsto_iff_norm_sub_tendsto_zero.2
  apply squeeze_zero' (Eventually.of_forall (fun n:ℕ=>norm_nonneg (reduced2 (n+2)-(2/27:ℂ)^2))) _
    (show Tendsto (fun n:ℕ=>secondRateConstant/Real.sqrt (n:ℝ)) atTop (𝓝 0) from by
      simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using ((tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul secondRateConstant))
  filter_upwards [eventually_ge_atTop N] with n hn
  exact h n hn

def variance (n:ℕ) : ℂ := normRead2 n-(normRead n)^2

theorem normRead_real (n:ℕ) : star (normRead n)=normRead n := by
  let v:=normalized n
  change star (star v ⬝ᵥ(Q n*ᵥv))=star v ⬝ᵥ(Q n*ᵥv)
  calc
    _ = star (Q n*ᵥv) ⬝ᵥv := (star_dotProduct (Q n*ᵥv) v).symm
    _ = _ := by rw [star_mulVec,←dotProduct_mulVec,Q_herm]

def centered (n:ℕ) := Q n*ᵥnormalized n-(normRead n) •normalized n

theorem variance_norm (n:ℕ) : variance n=star (centered n) ⬝ᵥcentered n := by
  let v:=normalized n
  let w:=Q n*ᵥv
  have h1 : star v ⬝ᵥw=normRead n := rfl
  have h2 : star w ⬝ᵥv=normRead n := by unfold w;rw [star_mulVec,←dotProduct_mulVec,Q_herm];rfl
  have h3 : star w ⬝ᵥw=normRead2 n := by unfold w;rw [star_mulVec,←dotProduct_mulVec,Q_herm,mulVec_mulVec];rfl
  have hv : star v ⬝ᵥv=1 := normalized_unit n
  change normRead2 n-(normRead n)^2=star (w-(normRead n) •v) ⬝ᵥ(w-(normRead n) •v)
  simp only [star_sub,star_smul,normRead_real,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,h1,h2,h3,hv,smul_eq_mul]
  ring

theorem variance_nonneg (n:ℕ) : 0≤(variance n).re := by
  have h:=dotProduct_star_self_nonneg (centered n)
  rw [←variance_norm] at h
  simpa using (Complex.le_def.mp h).1

theorem relative_variance_limit : Tendsto (fun n:ℕ=>variance (n+2)/(((n:ℂ)+2)/2)^6) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n:ℕ=>reduced (n+2)) atTop (𝓝 (2/27:ℂ)) := by
    simpa only [Function.comp_def,Nat.add_assoc] using reduced_limit.comp (tendsto_add_atTop_nat 1)
  have h2 := reduced_square_limit.sub (h1.pow 2)
  have hh : (fun n:ℕ=>variance (n+2)/(((n:ℂ)+2)/2)^6)=fun n:ℕ=>(64:ℂ)*(reduced2 (n+2)-reduced (n+2)^2) := by
    funext n
    unfold variance reduced2 reduced
    push_cast
    have hn : (n+2:ℂ)≠0 := by exact_mod_cast (show n+2≠0 by omega)
    field_simp [hn] <;> ring
  rw [hh]
  simpa using h2.const_mul (64:ℂ)

theorem physical_variance_limit : Tendsto (fun n:ℕ=>(variance (n+2)).re/(((n:ℝ)+2)/2)^6) atTop (𝓝 0) := by
  have h := (Complex.continuous_re.tendsto (0:ℂ)).comp relative_variance_limit
  have he : (fun n:ℕ=>(variance (n+2)).re/(((n:ℝ)+2)/2)^6)=fun n:ℕ=>(variance (n+2)/(((n:ℂ)+2)/2)^6).re := by
    funext n
    have hc : (((n:ℂ)+2)/2)^6=((((n:ℝ)+2)/2)^6:ℝ) := by push_cast;rfl
    rw [hc,Complex.div_ofReal_re]
  rw [he]
  simpa only [Function.comp_def,Complex.zero_re] using h

#print axioms eventual_second_rate
#print axioms variance_norm
#print axioms physical_variance_limit
end
end LQG.Geometry.CoherentGraspVarianceLimit
