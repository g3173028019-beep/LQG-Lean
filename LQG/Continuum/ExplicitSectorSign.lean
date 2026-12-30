import LQG.Continuum.FluxPeriodSign
import LQG.Continuum.GlobalFluxProbability
/-! The residual sign problem is reduced to one well-defined normalized
mass, not a count of sign assignments. The candidate event consists of
the 20 odd orthogonal labels, only on odd-sided tori. -/
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology BigOperators
namespace LQG.Continuum.Sheet.Twist
open LQG.Kinematics.Graph LQG.Continuum.CenterResidue
def oddFlux (l:ℕ):Set (Config l):={U|Odd (l+1) ∧
  (∑p:Fin 6,flux (asLinks U) (planes p).1 (planes p).2)≠0}
def validOdd (l:ℕ):Set (Config l):=oddFlux l \ forbidden l
def validOddMass (l:ℕ) (t:ℝ) (m:ℕ):ℝ:=
  (∫U,(validOdd l).indicator (absoluteWeight t m) U ∂linkLaw l)/totalMass l t m

theorem odd_measurable (l:ℕ):MeasurableSet (oddFlux l):=by
  let N:=fun U:Config l=>∑p:Fin 6,rawFlux U (planes p).1 (planes p).2
  have hm:Measurable N:=Finset.measurable_sum _ fun p _=>raw_measurable _ _ _
  have hc (U:Config l):(N U:F)=∑p:Fin 6,flux (asLinks U) (planes p).1 (planes p).2:=by simp [N,raw_cast]
  by_cases h:Odd (l+1)
  · have he:oddFlux l=N ⁻¹' {n:ℕ|¬Even n}:=by
      ext U;unfold oddFlux;simp only [mem_setOf_eq,h,true_and,mem_preimage]
      rw [←hc];exact not_congr ZMod.natCast_eq_zero_iff_even
    rw [he];exact hm (Set.to_countable _).measurableSet
  · have he:oddFlux l=∅:=by ext U;simp [oddFlux,h]
    rw [he];exact MeasurableSet.empty
theorem valid_measurable (l:ℕ):MeasurableSet (validOdd l):=(odd_measurable l).diff (forbidden_measurable l)

private theorem pointwise {l:ℕ} (t:ℝ) (m:ℕ) (U:Config l):
    |centerFactor t m U*absoluteWeight t m U-(absoluteWeight t m U+
      (cutoffPhase t m-1)*(validOdd l).indicator (absoluteWeight t m) U)| ≤
      2*(openSheet l).indicator (absoluteWeight t m) U+2*(forbidden l).indicator (absoluteWeight t m) U:=by
  classical
  let v:=absoluteWeight t m U
  let q:=cutoffPhase t m
  let a:=centerFactor t m U
  have hv:0≤v:=abs_nonneg _
  have ha:a=1∨a= -1:=(abs_eq (by norm_num:(0:ℝ)≤1)).mp (factor_abs t m U)
  have hq:q=1∨q= -1:=phase_cases t m
  have bounded:|a*v-(v+(q-1)*(validOdd l).indicator (absoluteWeight t m) U)|≤2*v:=by
    by_cases hu:U∈validOdd l <;> rcases ha with hh|hh <;> rcases hq with hk|hk <;>
      simp [hu,hh,hk,v,abs_of_nonneg (show 0≤absoluteWeight t m U from hv),abs_neg] <;>
      first | positivity | (rw [abs_of_nonpos (by linarith only [hv])] <;> linarith) | (rw [abs_of_nonneg (by linarith only [hv])] <;> linarith) | linarith
  by_cases ho:U∈openSheet l
  · exact bounded.trans (by rw [indicator_of_mem ho];exact le_add_of_nonneg_right (by apply mul_nonneg (by norm_num);exact (indicator_nonneg fun _ _=>abs_nonneg _) U))
  by_cases hf:U∈forbidden l
  · exact bounded.trans (by rw [indicator_of_mem hf];exact le_add_of_nonneg_left (by apply mul_nonneg (by norm_num);exact (indicator_nonneg fun _ _=>abs_nonneg _) U))
  have he:=period_character ho q
  have he':a=(if U∈oddFlux l then q else 1):=by
    by_cases h:U∈oddFlux l
    · rw [if_pos h];exact he.trans (if_pos h)
    · rw [if_neg h];exact he.trans (if_neg h)
  change |a*v-(v+(q-1)*(validOdd l).indicator (absoluteWeight t m) U)|≤_
  rw [he',indicator_of_notMem ho,indicator_of_notMem hf];simp only [mul_zero,add_zero]
  by_cases hb:U∈oddFlux l
  · have hu:U∈validOdd l:=⟨hb,hf⟩
    rw [if_pos hb,indicator_of_mem hu];change |q*v-(v+(q-1)*v)|≤0;ring_nf;simp
  · have hu:U∉validOdd l:=fun h=>hb h.1
    rw [if_neg hb,indicator_of_notMem hu];simp

theorem odd_mass_error {l m:ℕ} {t:ℝ} (ht:t∈band) (hm:1 ≤ m):
    |signedSectorMean l t m-(1+(cutoffPhase t m-1)*validOddMass l t m)| ≤
      2*openFraction l t m+2*forbiddenMass l t m:=by
  let μ:=linkLaw l
  let v:=absoluteWeight (l:=l) t m
  let c:=fun U:Config l=>centerFactor t m U*v U
  let w:=(validOdd l).indicator v
  let z:=totalMass l t m
  let q:=cutoffPhase t m
  have hz:0<z:=(floor_pos l m).trans_le (absolute_partition_lower hm ht)
  have hi:Integrable v μ:=total_integrable l t m
  have hj:Integrable c μ:=factor_integrable l t m
  have hw:Integrable w μ:=hi.indicator (valid_measurable l)
  have hE:=integral_mono ((hj.sub (hi.add (hw.const_mul (q-1)))).abs)
    (((hi.indicator (open_measurable l)).const_mul 2).add ((hi.indicator (forbidden_measurable l)).const_mul 2)) (pointwise t m)
  have hb:=abs_integral_le_integral_abs.trans hE
  change |∫U,c U-(v U+(q-1)*w U) ∂μ| ≤ ∫U,2*(openSheet l).indicator v U+2*(forbidden l).indicator v U ∂μ at hb
  have hsum:Integrable (fun U=>v U+(q-1)*w U) μ:=hi.add (hw.const_mul (q-1))
  rw [integral_sub hj hsum,integral_add hi (hw.const_mul (q-1)),integral_const_mul,
    integral_add ((hi.indicator (open_measurable l)).const_mul 2) ((hi.indicator (forbidden_measurable l)).const_mul 2),
    integral_const_mul,integral_const_mul] at hb
  change |(∫U,c U ∂μ)/z-(1+(q-1)*((∫U,w U ∂μ)/z))| ≤ _
  rw [show (∫U,c U ∂μ)/z-(1+(q-1)*((∫U,w U ∂μ)/z))=((∫U,c U ∂μ)-(z+(q-1)*(∫U,w U ∂μ)))/z by field_simp]
  rw [abs_div,abs_of_pos hz]
  exact (div_le_div_of_nonneg_right hb hz.le).trans_eq (by unfold openFraction forbiddenMass;dsimp [z,v,μ];ring)
#print axioms odd_mass_error
end LQG.Continuum.Sheet.Twist
