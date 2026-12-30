import LQG.Phenomenology.QuantumDensityThresholdSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Critical logarithmic law for the sLQC Weyl ratio
The threshold divergence of the toroidal denominator is logarithmic
with the sharp coefficient 1/π. The independently telescoped
difference tends to 2/π, so the first correction of F₁/F₀ has
the exact coefficient 2, not a power of the spectral gap. -/
namespace LQG.Phenomenology.DensityThreshold
open LQG.Phenomenology.DensityMeasure LQG.Phenomenology.DensityWeyl
open Real Filter Set
open scoped Topology
noncomputable section

def logScale (w:ℝ):ℝ:=-log (1-w)
def ratio (w:ℝ):ℝ:=realExpansion 1 w/realExpansion 0 w
def offset:ℝ:=1-∑'n:ℕ,remainder n

theorem log_complement {w:ℝ}(hw:0≤w)(h1:w<1):
    realExpansion 0 w-(1/π)*logScale w=1-w*∑'n:ℕ,remainder n*w^n:=by
  let a:=fun k:ℕ=>w^(k+1)/((k:ℝ)+1)
  let b:=fun k:ℕ=>remainder k*w^k
  have hl:HasSum a (logScale w):=hasSum_pow_div_log_of_abs_lt_one (by simpa [abs_of_nonneg hw] using h1)
  have hb:Summable b:=by
    apply remainder_sum.of_nonneg_of_le
    · intro k;exact mul_nonneg (remainder_range k).1 (pow_nonneg hw _)
    · intro k;simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ hw h1.le : w^k≤1) (remainder_range k).1
  have ht:HasSum (fun n:ℕ=>DensityWeyl.weight 0 (n+1)*w^(n+1)) ((1/π)*(logScale w)-w*∑'k,b k):=by
    have h:=(hl.mul_left (1/π)).sub (hb.hasSum.mul_left w)
    convert h using 1 <;> try rfl
    funext n;dsimp [DensityWeyl.weight,a,b,remainder];rw [pow_succ];ring
  unfold realExpansion
  rw [(positive_series hw h1 0).tsum_eq_zero_add,ht.tsum_eq]
  norm_num [DensityWeyl.weight,wallis,Nat.centralBinom,b];ring

theorem one_sub_to_zero:Tendsto (fun w:ℝ=>1-w) (𝓝[<] 1) (𝓝[>] 0):=by
  have hi:Tendsto id (𝓝[<](1:ℝ)) (𝓝 1):=tendsto_id.mono_left nhdsWithin_le_nhds
  apply tendsto_nhdsWithin_iff.mpr;constructor
  · simpa only [sub_self,id_eq] using (tendsto_const_nhds (x:=(1:ℝ))).sub hi
  · filter_upwards [self_mem_nhdsWithin] with w hw;change 0<1-w;exact sub_pos.mpr hw

theorem logScale_limit:Tendsto logScale (𝓝[<](1:ℝ)) atTop:=
  tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp one_sub_to_zero)

theorem log_remainder_limit:Tendsto (fun w=>realExpansion 0 w-(1/π)*logScale w) (𝓝[<] 1) (𝓝 offset):=by
  have hi:Tendsto id (𝓝[<](1:ℝ)) (𝓝 1):=tendsto_id.mono_left nhdsWithin_le_nhds
  have h:=abel_summable remainder_sum (fun n=>(remainder_range n).1)
  have hh:=(tendsto_const_nhds (x:=(1:ℝ))).sub (hi.mul h);rw [one_mul] at hh
  apply hh.congr';filter_upwards [hi.eventually (lt_mem_nhds zero_lt_one),self_mem_nhdsWithin] with w hw h1
  exact (log_complement hw.le h1).symm

theorem log_coefficient:Tendsto (fun w=>realExpansion 0 w/logScale w) (𝓝[<] 1) (𝓝 (1/π)):=by
  have h:=(log_remainder_limit.div_atTop logScale_limit).add (tendsto_const_nhds (x:=(1/π)))
  rw [zero_add] at h;apply h.congr'
  filter_upwards [logScale_limit.eventually_gt_atTop 0] with w hw
  change (realExpansion 0 w-(1/π)*logScale w)/logScale w+1/π=_
  field_simp [hw.ne'];ring

theorem ratio_correction:Tendsto (fun w=>logScale w*(1-ratio w)) (𝓝[<] 1) (𝓝 2):=by
  have h:=gap_limit.div log_coefficient (by positivity [pi_pos])
  rw [show (2/π)/(1/π)=2 by field_simp] at h
  have hi:Tendsto id (𝓝[<](1:ℝ)) (𝓝 1):=tendsto_id.mono_left nhdsWithin_le_nhds
  apply h.congr'
  filter_upwards [hi.eventually (lt_mem_nhds zero_lt_one),self_mem_nhdsWithin,logScale_limit.eventually_gt_atTop 0] with w hw h1 hL
  have hf:realExpansion 0 w≠0:=(exterior_ratio hw.le h1).1.ne'
  change (realExpansion 0 w-realExpansion 1 w)/(realExpansion 0 w/logScale w)=logScale w*(1-realExpansion 1 w/realExpansion 0 w)
  field_simp [hf,hL.ne']

theorem ratio_limit:Tendsto ratio (𝓝[<](1:ℝ)) (𝓝 1):=by
  have h:=(tendsto_const_nhds (x:=(1:ℝ))).sub (ratio_correction.div_atTop logScale_limit)
  rw [sub_zero] at h;apply h.congr'
  filter_upwards [logScale_limit.eventually_gt_atTop 0] with w hw
  field_simp [hw.ne'];ring

theorem log_edge_factor:Tendsto (fun w:ℝ=>(1-w)*logScale w) (𝓝[<] 1) (𝓝 0):=by
  have h:=((tendsto_log_mul_rpow_nhdsGT_zero (by norm_num:(0:ℝ)<1)).comp one_sub_to_zero).neg
  simpa [Function.comp_def,logScale,mul_comm] using h

end
end LQG.Phenomenology.DensityThreshold
#print axioms LQG.Phenomenology.DensityThreshold.ratio_correction
