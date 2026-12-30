import LQG.Continuum.PhysicalCenterBalance
/-! A distinct finite-cutoff statement. A single limiting fugacity suppresses
the center asymptotically. Allowing the fugacity to vary with m, there is
also an *exact* zero at every sufficiently large Casimir cap A=3m+1. -/
noncomputable section
open Filter Real Set
open scoped Topology BigOperators
namespace LQG.Continuum.CenterResidue
open HanFace

private theorem endpoints : eta lowerT<0 ∧ 0<eta upperT := by
  have hab : lowerT≤upperT := by norm_num [lowerT,upperT]
  have hl := left_mem_Icc.mpr hab
  have hu := right_mem_Icc.mpr hab
  have p1 : packet true lowerT 0 0 < -1/100000 := by
    norm_num [packet,step,probe,rel,cas,lowerT,Fin.reduceFinMk]
  have p2 : 1/100000 < packet true upperT 0 0 := by
    norm_num [packet,step,probe,rel,cas,upperT,Fin.reduceFinMk]
  have h1 := abs_le.mp (uniform_error true hl 0)
  have h2 := abs_le.mp (uniform_error true hu 0)
  have hp1 : 0<(lowerT^3-1)/(lowerT^3+1) := by norm_num [lowerT]
  have hp2 : 0<(upperT^3-1)/(upperT^3+1) := by norm_num [upperT]
  exact ⟨mul_neg_of_pos_of_neg hp1 (div_neg_of_neg_of_pos (by linarith) (by linarith [denominator_lower hl])),
    mul_pos hp2 (div_pos (by linarith) (by linarith [denominator_lower hu]))⟩

private theorem signed_cont (A:ℕ) (b:Bool) : Continuous (fun t:ℝ=>signedFace (t^3/4) A b) := by
  simp_rw [signed_stacks]
  apply continuous_finsetSum;intro n hn
  exact continuous_const.mul (show Continuous (fun t:ℝ=>weight (t^3/4) n) by unfold weight;fun_prop)

private theorem ratio_cont {m:ℕ} (hm:1≤m) :
    ContinuousOn (fun t:ℝ=>demod (t^3/4) m) band := by
  have hp : ∀t∈band,signedFace (t^3/4) (3*m+1) false ≠ 0 := by
    intro t ht;simpa [signedFace,sgn] using (positive_partition (band_switch ht).1 (A:=3*m+1) (by omega)).ne'
  change ContinuousOn (fun t:ℝ=>(-1:ℝ)^m*signedFace (t^3/4) (3*m+1) true / signedFace (t^3/4) (3*m+1) false) band
  exact (continuousOn_const.mul (signed_cont (3*m+1) true).continuousOn).div (signed_cont (3*m+1) false).continuousOn hp

theorem finite_balanced :
    ∀ᶠ m:ℕ in atTop,∃ l:ℝ,(5373215/10000000:ℝ)<l ∧ l<(5373341/10000000:ℝ) ∧
      (face l (3*m+1)).eval (-1)=0 ∧ 0<(face l (3*m+1)).eval 1 := by
  have hab : lowerT≤upperT := by norm_num [lowerT,upperT]
  have lo := (physical_center_limit (left_mem_Icc.mpr hab)).eventually_lt_const endpoints.1
  have hi := (physical_center_limit (right_mem_Icc.mpr hab)).eventually_const_lt endpoints.2
  filter_upwards [eventually_ge_atTop 1,lo,hi] with m hm hlo hhi
  obtain ⟨t,ht,h0⟩ := intermediate_value_Icc hab (ratio_cont hm) ⟨hlo.le,hhi.le⟩
  refine ⟨t^3/4,?_,?_,?_,positive_partition (band_switch ht).1 (by omega)⟩
  · have h := pow_le_pow_left₀ (by norm_num [lowerT] : 0≤lowerT) ht.1 3
    norm_num [lowerT] at h;linarith
  · have h0t : 0≤t := (by norm_num [lowerT]:0≤lowerT).trans ht.1
    have h := pow_le_pow_left₀ h0t ht.2 3
    norm_num [upperT] at h;linarith
  · unfold demod at h0
    rcases div_eq_zero_iff.mp h0 with h|h
    · exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (by norm_num))
    · exact ((positive_partition (band_switch ht).1 (A:=3*m+1) (by omega)).ne' h).elim

#print axioms finite_balanced
end LQG.Continuum.CenterResidue
