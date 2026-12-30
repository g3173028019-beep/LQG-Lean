import LQG.Phenomenology.SolvableClockSpatialBornTail

/-! # Logarithmic volume cells and the cumulative Born observable
For a detector that resolves only N≥N₀ one must sum the actual volume probabilities.
These are genuine discrete cells: their normalization follows from the finite
difference of log(4N)⁻⁵, not from replacing the lattice by continuum measure. -/
namespace LQG.Phenomenology.ClockReturn.Front
open LQG.Phenomenology.ClockReturn.Quadrature Real Filter Set
open scoped Topology
noncomputable section

def clockGap(n:ℕ):ℝ:=centerTime (n+1)-centerTime n
def logSurvival(n:ℕ):ℝ:=(centerTime n^5)⁻¹
def cell(n:ℕ):ℝ:=logSurvival n-logSurvival (n+1)

theorem count_succ(n:ℕ):count (n+1)=count n+1:=by unfold count;push_cast;ring

theorem gap_value(n:ℕ):clockGap n=log ((count n+1)/count n):=by
  have h:=count_pos n
  change log (4*count (n+1))-log (4*count n)=_
  rw [count_succ,←log_div (by positivity) (by positivity)];congr 1;field_simp

theorem gap_bracket(n:ℕ):1/(count n+1)≤clockGap n ∧ clockGap n≤1/count n:=by
  rw [gap_value];have h:=count_pos n
  have a:0<(count n+1)/count n:=by positivity
  constructor
  · apply le_trans _ (one_sub_inv_le_log_of_pos a);rw [inv_div];field_simp;ring_nf;exact le_rfl
  · apply (log_le_sub_one_of_pos a).trans;field_simp;ring_nf;exact le_rfl

theorem count_infty:Tendsto count atTop atTop:=tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

theorem gap_pos(n:ℕ):0<clockGap n:=(by positivity [count_pos n] : 0<1/(count n+1)).trans_le (gap_bracket n).1

theorem gap_zero:Tendsto clockGap atTop (𝓝 0):=squeeze_zero (fun n=>(gap_pos n).le) (fun n=>(gap_bracket n).2) (count_infty.const_div_atTop 1)

theorem gap_normalized:Tendsto (fun n=>count n*clockGap n) atTop (𝓝 1):=by
  have lo:Tendsto (fun n=>1-1/(count n+1)) atTop (𝓝 1):=by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub ((count_infty.atTop_add (tendsto_const_nhds (x:=(1:ℝ)))).const_div_atTop 1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lo tendsto_const_nhds
  · intro n;have h:=count_pos n
    calc _=count n*(1/(count n+1)):=by field_simp <;> ring
         _≤_:=mul_le_mul_of_nonneg_left (gap_bracket n).1 h.le
  · intro n;have h:=count_pos n
    calc _≤count n*(1/count n):=mul_le_mul_of_nonneg_left (gap_bracket n).2 h.le
         _=_:=by field_simp

theorem adjacent_ratio:Tendsto (fun n=>centerTime n/centerTime (n+1)) atTop (𝓝 1):=by
  have hi: Tendsto (fun n=>(centerTime (n+1))⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (center_infty.comp (tendsto_add_atTop_nat 1))
  have H:=(tendsto_const_nhds (x:=(1:ℝ))).sub (gap_zero.mul hi)
  simp only [mul_zero,sub_zero] at H;apply H.congr;intro n
  unfold clockGap;field_simp [(center_positive (n+1)).ne'] <;> ring

theorem cell_positive(n:ℕ):0<cell n:=by
  have h:centerTime n<centerTime (n+1):=sub_pos.mp (gap_pos n)
  unfold cell logSurvival;apply sub_pos.mpr
  apply inv_lt_inv₀ (by positivity [center_positive (n+1)]) (by positivity [center_positive n]) |>.mpr
  exact pow_lt_pow_left₀ h (center_positive n).le (by decide)

theorem log_survival_zero:Tendsto logSurvival atTop (𝓝 0):=by
  have H:=(tendsto_inv_atTop_zero.comp center_infty).pow 5
  change Tendsto (fun n=>(centerTime n^5)⁻¹) atTop (𝓝 0);simpa using H

theorem mesh_mass:Tendsto (fun n=>count n*centerTime n^6*cell n) atTop (𝓝 5):=by
  let q(n:ℕ):=centerTime n/centerTime (n+1)
  have h:Tendsto q atTop (𝓝 1):=adjacent_ratio
  have H:=gap_normalized.mul ((((h.add (h.pow 2)).add (h.pow 3)).add (h.pow 4)).add (h.pow 5))
  norm_num at H;apply H.congr;intro n
  unfold q clockGap cell logSurvival
  field_simp [(center_positive n).ne',(center_positive (n+1)).ne'];ring

end
end LQG.Phenomenology.ClockReturn.Front
#print axioms LQG.Phenomenology.ClockReturn.Front.mesh_mass
