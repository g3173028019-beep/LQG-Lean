import LQG.Continuum.CenterConvergenceRate
/-! Han 2612.40411v1 Eqs. (11), (33), original zero-boost, all-spin
plaquette not an external asymptotic hypothesis. Exact group center ratio,
uniform exponential error on the certified fugacity band, and existence of
a balanced theory throughout the physical growing sequence of Casimir caps. -/
noncomputable section
open Filter Real
open scoped Topology
namespace LQG.Continuum.CenterResidue
open HanFace

def demod (l:ℝ) (m:ℕ) := (-1:ℝ)^m*(face l (3*m+1)).eval (-1)/(face l (3*m+1)).eval 1
def pref (t:ℝ) := (t^3-1)/(t^3+1)

private theorem pref_bounds {t:ℝ} (ht:t∈band) : 0<pref t ∧ pref t≤1 := by
  have h1 : 1<t := by have h:=ht.1;unfold lowerT at h;linarith
  have h3 := one_lt_pow₀ h1 (show (3:ℕ)≠0 by decide)
  unfold pref;constructor
  · exact div_pos (by linarith) (by linarith)
  · apply (div_le_one (by linarith)).2;linarith

theorem physical_ratio_exact {t:ℝ} (ht:t∈band) {m:ℕ} (hm:1≤m) :
    demod (t^3/4) m=pref t*(adjusted true t m/adjusted false t m) := by
  let z:=t^3
  let P:=measureFactor (fug t (3*m))
  let F:= (face (t^3/4) (3*m+1)).eval 1
  let G:= (face (t^3/4) (3*m+1)).eval (-1)
  let s:=(-1:ℝ)^m
  have h0 : 1<t := by have h:=ht.1;unfold lowerT at h;linarith
  have hz : 1<z := one_lt_pow₀ h0 (by decide)
  have hP : 0<P := (product_positive (q:=fug t (3*m)) (fun i=>rel_lt_one ht _ (by omega))).1
  have hF : 0<F := positive_partition (band_switch ht).1 (by omega)
  have hf : adjusted false t m=(1-z⁻¹)*P*(F/z^m) := by simp [adjusted,sgn,P,signedFace,F,z]
  have hg : adjusted true t m=(1+z⁻¹)*P*(s*G/z^m) := by
    simp only [adjusted,signedFace,sgn,ite_true,neg_one_mul,inv_neg,sub_neg_eq_add]
    change (1+z⁻¹)*P*(G/(-z)^m)=_
    rw [neg_eq_neg_one_mul z,mul_pow,div_eq_mul_inv,mul_inv,←inv_pow]
    have hin : ((-1:ℝ)^m)⁻¹=(-1:ℝ)^m := by rw [←inv_pow];norm_num
    simp [s,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc,hin]
  rw [hf,hg]
  change s*G/F=(z-1)/(z+1)*((1+z⁻¹)*P*(s*G/z^m)/((1-z⁻¹)*P*(F/z^m)))
  have hi : 0<1-z⁻¹ := sub_pos.mpr ((inv_lt_one₀ (by linarith : 0<z)).2 hz)
  field_simp [hP.ne',hF.ne',hi.ne',show z≠0 by linarith,show z+1≠0 by linarith]
  <;> ring

theorem physical_center_limit {t:ℝ} (ht:t∈band) :
    Tendsto (demod (t^3/4)) atTop (𝓝 (eta t)) := by
  have hd : allMean false t 0≠0 := by linarith [denominator_lower ht]
  apply Tendsto.congr' ((eventually_ge_atTop (1:ℕ)).mono (fun m hm => (physical_ratio_exact ht hm).symm))
  exact ((adjusted_tendsto true ht).div (adjusted_tendsto false ht) hd).const_mul (pref t)

private theorem allMean_abs {t:ℝ} (ht:t∈band) (b:Bool) : |allMean b t 0|≤2 := by
  have h1 : 1≤t := by have h:=ht.1;unfold lowerT at h;linarith
  have h2 : t≤2 := by have h:=ht.2;unfold upperT at h;linarith
  exact le_of_tendsto' (converge_modes b ht 0).abs (fun n => packet_bounded b h1 h2 n 0)

private theorem ratio_error {a b A B E:ℝ} (hb:1/4≤b) (hB:1/2≤B) (hA:|A|≤2)
    (ha:|a-A|≤E) (hd:|b-B|≤E) :
    |a/b-A/B|≤20*E := by
  have hE : 0≤E := (abs_nonneg _).trans ha
  have hb0 : 0<b := by linarith
  have hB0 : 0<B := by linarith
  have hi : b⁻¹≤4 := by rw [←one_div,div_le_iff₀ hb0];linarith
  have hi' : (b*B)⁻¹≤8 := by
    rw [←one_div,div_le_iff₀ (mul_pos hb0 hB0)]
    linarith [mul_le_mul hb hB (by norm_num) hb0.le]
  have he : a/b-A/B=(a-A)*b⁻¹+A*(B-b)*(b*B)⁻¹ := by field_simp;ring
  rw [he]
  calc _ ≤ _ := abs_add_le _ _
       _ ≤ E*4+(2*E)*8 := by
         simp only [abs_mul,abs_of_pos (inv_pos.mpr hb0),abs_of_pos (inv_pos.mpr (mul_pos hb0 hB0)),abs_sub_comm B b]
         exact add_le_add (mul_le_mul ha hi (inv_pos.mpr hb0).le hE)
           (mul_le_mul (mul_le_mul hA hd (abs_nonneg _) (by norm_num)) hi' (inv_pos.mpr (mul_pos hb0 hB0)).le (by positivity))
       _ = _ := by ring

/-- The rate and the starting cutoff are independent of t across the band. -/
theorem physical_exponential :
    ∃ M:ℕ, ∀ m≥M,∀ t∈band,|demod (t^3/4) m-eta t|≤20*envelope*rate^m := by
  have hr := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num [rate,tilt]:0≤rate) (by norm_num [rate,tilt]:rate<1)
  have he : Tendsto (fun m:ℕ=>envelope*rate^m) atTop (𝓝 0) := by simpa using hr.const_mul envelope
  obtain ⟨M,hM⟩ := eventually_atTop.1 (he.eventually_le_const (by norm_num : (0:ℝ)<1/4))
  refine ⟨max M 2,?_⟩
  intro m hm t ht
  have hm2 : 2≤m := by omega
  have h1 := adjusted_exponential true ht hm2
  have h0 := adjusted_exponential false ht hm2
  have HB := denominator_lower ht
  have hb : 1/4≤adjusted false t m := by linarith [(abs_le.mp h0).1,hM m (by omega)]
  have h := ratio_error hb HB (allMean_abs ht true) h1 h0
  rw [physical_ratio_exact ht (by omega),eta]
  change |pref t*_-pref t*_|≤_
  rw [←mul_sub,abs_mul,abs_of_pos (pref_bounds ht).1]
  exact ((mul_le_of_le_one_left (abs_nonneg _) (pref_bounds ht).2).trans h).trans (by ring_nf;rfl)

/-- Tuning one fixed fugacity kills the actual signed/positive center ratio
as m grows, not just a truncated asymptotic surrogate. -/
theorem balanced_physical_exists :
    ∃ l:ℝ, (5373215/10000000:ℝ)<l ∧ l<(5373341/10000000:ℝ) ∧
      Tendsto (fun m:ℕ=>(face l (3*m+1)).eval (-1)/(face l (3*m+1)).eval 1) atTop (𝓝 0) := by
  obtain ⟨t,ht,h0,hl,hu⟩ := balanced_exists
  refine ⟨t^3/4,hl,hu,?_⟩
  have hd := (physical_center_limit ht).abs
  rw [h0,abs_zero] at hd
  have ha (m:ℕ) : |demod (t^3/4) m| =
      |(face (t^3/4) (3*m+1)).eval (-1)/(face (t^3/4) (3*m+1)).eval 1| := by simp [demod,abs_div,abs_mul,abs_pow]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [sub_zero,Real.norm_eq_abs,←ha] using hd
#print axioms physical_center_limit
#print axioms physical_exponential
#print axioms balanced_physical_exists
end LQG.Continuum.CenterResidue
