import LQG.Phenomenology.QuantumDensityExterior
import LQG.Phenomenology.HorizonLogCorrection
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Critical logarithm of the actual toroidal Weyl series
U_n=n c_n² tends to 1/π by the independent Wallis theorem also used
for horizon counting. Its exact increment telescopes the entire
difference F₀−F₁, and bounds the harmonic remainder in F₀. -/
namespace LQG.Phenomenology.DensityThreshold
open LQG.Phenomenology.DensityMeasure LQG.Phenomenology.DensityWeyl
open Real Filter Set Finset
open scoped Topology
noncomputable section

def U (n:ℕ):ℝ:=n*(wallis n)^2
def gap (n:ℕ):ℝ:=(wallis n-wallis (n+1))*wallis n
def remainder (n:ℕ):ℝ:=(1/π)/((n:ℝ)+1)-wallis (n+1)^2
def ceiling (n:ℕ):ℝ:=U (n+1)+(1/π)/(4*((n:ℝ)+1))

theorem U_inc (n:ℕ):U (n+1)-U n=(wallis n)^2/(4*((n:ℝ)+1)):=by
  unfold U;rw [wallis_step];push_cast;field_simp;ring

theorem U_limit:Tendsto U atTop (𝓝 (1/π)):=by
  have h:=Horizon.normalized_central_limit.pow 2
  have hlim:(1/sqrt π)^2=1/π:=by rw [div_pow,one_pow,sq_sqrt pi_pos.le]
  rw [hlim] at h
  apply h.congr';filter_upwards with n
  unfold Horizon.normalizedCentral U wallis;rw [div_pow,mul_pow,sq_sqrt (by positivity)];ring

theorem U_cap (n:ℕ):U n≤1/π:=by
  apply Monotone.ge_of_tendsto _ U_limit n
  apply monotone_nat_of_le_succ;intro k;apply sub_nonneg.mp;rw [U_inc];positivity

theorem ceiling_anti:Antitone ceiling:=by
  apply antitone_nat_of_succ_le;intro n
  have hc:=U_cap (n+1)
  change (n+1:ℕ)*(wallis (n+1))^2≤1/π at hc
  have hh:=U_inc (n+1);push_cast at hh hc
  unfold ceiling;push_cast
  rw [sub_eq_iff_eq_add.mp hh]
  have hn:(0:ℝ)<n+1:=by positivity
  have hn':(0:ℝ)<n+1+1:=by positivity
  field_simp [pi_pos,hn,hn'] at hc ⊢
  nlinarith [pi_pos]

theorem ceiling_limit:Tendsto ceiling atTop (𝓝 (1/π)):=by
  have h:=U_limit.comp (tendsto_add_atTop_nat 1)
  have h':= (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul ((1/π)/4)
  simpa only [mul_zero,add_zero] using (h.add h').congr' (Eventually.of_forall (fun n=>by change U (n+1)+((1/π)/4)*(1/((n:ℝ)+1))=ceiling n;unfold ceiling;field_simp))

theorem remainder_range (n:ℕ):0≤remainder n ∧ remainder n≤((1/π)/4)*(1/((n:ℝ)+1)^2):=by
  have hu:=U_cap (n+1);unfold U at hu;push_cast at hu
  have hv:=ceiling_anti.le_of_tendsto ceiling_limit n;unfold ceiling U at hv;push_cast at hv
  unfold remainder
  constructor
  · exact sub_nonneg.mpr ((le_div_iff₀ (by positivity)).mpr (by linarith))
  · have h:0<(n:ℝ)+1:=by positivity
    field_simp [pi_pos,h] at hv ⊢;nlinarith

theorem remainder_sum:Summable remainder:=by
  have h0:Summable (fun n:ℕ=>1/(n:ℝ)^2):=Real.summable_one_div_nat_pow.mpr (by decide)
  have h1:=((summable_nat_add_iff 1).mpr h0).mul_left ((1/π)/4)
  apply h1.of_nonneg_of_le (fun n=>(remainder_range n).1)
  intro n;simpa only [Nat.cast_add,Nat.cast_one] using (remainder_range n).2

theorem gap_inc (n:ℕ):gap n=2*(U (n+1)-U n):=by
  unfold gap;rw [U_inc,wallis_step];field_simp;ring

theorem gap_sum:HasSum gap (2/π):=by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n=>mul_nonneg (sub_nonneg.mpr (wallis_desc n).le) (wallis_bounds n).1.le) _).mpr
  have hp (n:ℕ):(∑k∈range n,gap k)=2*U n:=by
    induction n with
    | zero=>simp [U]
    | succ n ih=>rw [sum_range_succ,ih,gap_inc];ring
  change Tendsto (fun n=>∑k∈range n,gap k) atTop (𝓝 (2/π))
  simpa only [hp,div_eq_mul_inv,one_mul] using U_limit.const_mul 2

theorem abel_summable {a:ℕ→ℝ}(ha:Summable a)(hp:∀n,0≤a n):
    Tendsto (fun w:ℝ=>∑' k:ℕ,a k*w^k) (𝓝[<] 1) (𝓝 (∑'k:ℕ,a k)):=by
  have hi:Tendsto id (𝓝[<](1:ℝ)) (𝓝 1):=tendsto_id.mono_left nhdsWithin_le_nhds
  apply tendsto_tsum_of_dominated_convergence (bound:=a) ha
  · intro k;simpa using (hi.pow k).const_mul (a k)
  · filter_upwards [hi.eventually (lt_mem_nhds zero_lt_one),self_mem_nhdsWithin] with w hw hh
    have h1:w<1:=hh;change 0<w at hw;intro k;rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hp _) (pow_nonneg hw.le _))]
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hw.le h1.le) (hp k)).trans_eq (mul_one _)

theorem gap_limit:Tendsto (fun w:ℝ=>realExpansion 0 w-realExpansion 1 w) (𝓝[<] 1) (𝓝 (2/π)):=by
  have h:=abel_summable gap_sum.summable (fun n=>mul_nonneg (sub_nonneg.mpr (wallis_desc n).le) (wallis_bounds n).1.le)
  rw [gap_sum.tsum_eq] at h
  have hi:Tendsto id (𝓝[<](1:ℝ)) (𝓝 1):=tendsto_id.mono_left nhdsWithin_le_nhds
  apply h.congr';filter_upwards [hi.eventually (lt_mem_nhds zero_lt_one),self_mem_nhdsWithin] with w hw hh
  have h1:w<1:=hh;change 0<w at hw;unfold realExpansion
  rw [←(positive_series hw.le h1 0).tsum_sub (positive_series hw.le h1 1)];apply tsum_congr;intro k
  simp [gap,DensityWeyl.weight,Nat.add_comm,sub_mul]

end
end LQG.Phenomenology.DensityThreshold
#print axioms LQG.Phenomenology.DensityThreshold.gap_limit
#print axioms LQG.Phenomenology.DensityThreshold.remainder_sum
