import LQG.Phenomenology.HybridMSOriginalParityInverseRepair
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic

/-! Direct Hilbert parity-tail boundary pairing of the original odd
MS coefficient. Actual decaying tails have vanishing boundary
pairing at infinity; the physical lower endpoint remains exactly
zero. The Hilbert membership of these parity inputs is the earlier
inverse-half source estimate, not presumed for all l1 sources. -/
namespace LQG.Phenomenology.HybridMSOriginalParityLimitRepair
open HybridMSOriginalParityInverseRepair
open HybridMSOriginalEnergyRepair (Geo chi)
open scoped Topology BigOperators ENNReal InnerProductSpace
open Filter
local instance : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
set_option maxHeartbeats 400000

/-- The actual decaying parity-tail formula tends to zero, by a
comparison with the full ordinary absolutely summable source tail. -/
theorem actual_parity_tail_limit (d : ℕ→ℂ) (hd : Summable (fun n=>‖d n‖)) :
    Tendsto (parityTail d) atTop (𝓝 0) := by
  have hshift : ∀ n : ℕ,Summable (fun k : ℕ=>‖d (k+(n+1))‖) :=
    fun n => (summable_nat_add_iff (n+1)).mpr hd
  have hlim : Tendsto (fun n : ℕ=>∑' k : ℕ,‖d (k+(n+1))‖) atTop (𝓝 0) := by
    have hs := hd.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have he := hs.const_sub (∑' n : ℕ,‖d n‖)
    convert he using 1
    · funext n
      have hh := hd.sum_add_tsum_nat_add (n+1)
      change (∑' k : ℕ,‖d (k+(n+1))‖) =
        (∑' k : ℕ,‖d k‖)-(∑ k ∈ Finset.range (n+1),‖d k‖)
      linarith
    · ring
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _=>norm_nonneg _) _ hlim
  intro n
  have hsub : Summable (fun k : ℕ=>‖d (n+1+2*k)‖) :=
    hd.comp_injective (show Function.Injective (fun k : ℕ=>n+1+2*k) by
      intro a b hab; change n+1+2*a=n+1+2*b at hab; omega)
  unfold parityTail
  rw [norm_neg]
  calc
    _ ≤ ∑' k : ℕ,‖d (n+1+2*k)‖ := norm_tsum_le_tsum_norm hsub
    _ ≤ ∑' k : ℕ,‖d (k+(n+1))‖ :=
      hsub.tsum_le_tsum_of_inj (fun k : ℕ=>2*k)
        (by intro a b hab; change 2*a=2*b at hab; omega)
        (fun k _=>norm_nonneg _)
        (fun k=>by rw [show n+1+2*k=2*k+(n+1) by omega]) (hshift n)

theorem actual_physical_chi_limit (d : ℕ→ℂ) (hd : Summable (fun n=>‖d n‖)) :
    Tendsto (physicalChi d) atTop (𝓝 0) := by
  apply (actual_parity_tail_limit d hd).congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  simp [physicalChi,show n≠0 by omega]

/-- Exact complex finite summation by parts for the adjoint odd row:
the imaginary self-pairing is a pure physical endpoint term. -/
theorem actual_odd_pair_boundary (χ : ℕ→ℂ) (N : ℕ) :
    (∑ k ∈ Finset.range N, ((starRingEnd ℂ) (χ (k+2)-χ k)*χ (k+1)).re)
      = ((starRingEnd ℂ) (χ (N+1))*χ N).re-((starRingEnd ℂ) (χ 1)*χ 0).re := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,ih]
    simp only [map_sub,sub_mul,Complex.sub_re]
    simp [Complex.mul_re] <;> ring

lemma actual_odd_pair_component (c : ℝ) (f : ℕ→ℂ) (n : ℕ) :
    ((starRingEnd ℂ) (Lambda c f (n+1))*f (n+1)).im =
      -Real.sqrt c*((starRingEnd ℂ) (chi f (n+2)-chi f n)*chi f (n+1)).re := by
  unfold Lambda
  rw [show n+1-1=n by omega]
  simp [chi,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im] <;> ring

/-- For the actual physical inverse parity column and its actual source
in the genuine Hilbert space, the imaginary self-pairing of the
physical Λ₀ row vanishes. This is the actual boundary cancellation
used in the original dissipative inverse proof. -/
theorem actual_odd_parity_self_pair_real (c : ℝ) (d : ℕ→ℂ)
    (hd : Summable (fun n=>‖d n‖)) (h z : Geo)
    (hh : ∀ n, h n=physicalInverse d n)
    (hz : ∀ n, z n=Lambda c (physicalInverse d) n) :
    (⟪z,h⟫_ℂ).im=0 := by
  have hzero : z 0=0 := by rw [hz]; simp [Lambda]
  have hs : Summable (fun n : ℕ => ⟪z n,h n⟫_ℂ) := lp.summable_inner z h
  have hsi : Summable (fun n : ℕ => (⟪z n,h n⟫_ℂ).im) := Complex.imCLM.summable hs
  have hsub := (summable_nat_add_iff 1).mpr hsi
  have hlim := hsub.hasSum.tendsto_sum_nat
  have hsum : ∀ N : ℕ, (∑ k ∈ Finset.range N, (⟪z (k+1),h (k+1)⟫_ℂ).im)
      = -Real.sqrt c*((starRingEnd ℂ) (physicalChi d (N+1))*physicalChi d N).re := by
    intro N
    have he : ∀ k : ℕ, (⟪z (k+1),h (k+1)⟫_ℂ).im =
      -Real.sqrt c*((starRingEnd ℂ) (physicalChi d (k+2)-physicalChi d k)*physicalChi d (k+1)).re := by
      intro k
      rw [RCLike.inner_apply,hz,hh]
      rw [show physicalInverse d (k+1)*(starRingEnd ℂ) (Lambda c (physicalInverse d) (k+1)) =
        (starRingEnd ℂ) (Lambda c (physicalInverse d) (k+1))*physicalInverse d (k+1) by ring,
        actual_odd_pair_component,actual_inverse_chi,actual_inverse_chi,actual_inverse_chi]
    simp_rw [he]
    rw [← Finset.mul_sum,actual_odd_pair_boundary]
    simp [physical_endpoint]
  have htail := actual_physical_chi_limit d hd
  have htail1 := htail.comp (tendsto_add_atTop_nat 1)
  have hconj : Tendsto (fun n : ℕ=>(starRingEnd ℂ) (physicalChi d (n+1))) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ=>star (physicalChi d (n+1))) atTop (𝓝 0)
    simpa only [Function.comp_def,star_zero] using (continuous_star.continuousAt.tendsto.comp htail1)
  have hprod := hconj.mul htail
  have hre : Tendsto (fun n : ℕ=>((starRingEnd ℂ) (physicalChi d (n+1))*physicalChi d n).re) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,Complex.zero_re] using
      (Complex.continuous_re.continuousAt.tendsto.comp hprod)
  have hlim0 : Tendsto (fun N : ℕ=>∑ k ∈ Finset.range N,(⟪z (k+1),h (k+1)⟫_ℂ).im)
      atTop (𝓝 0) := by
    simp_rw [hsum]
    simpa only [mul_zero] using hre.const_mul (-Real.sqrt c)
  have hres := tendsto_nhds_unique hlim hlim0
  rw [lp.inner_eq_tsum,Complex.im_tsum hs,hsi.tsum_eq_zero_add,hres,hzero,inner_zero_left]
  simp

#print axioms actual_parity_tail_limit
#print axioms actual_odd_pair_boundary
#print axioms actual_odd_pair_component
#print axioms actual_odd_parity_self_pair_real
end LQG.Phenomenology.HybridMSOriginalParityLimitRepair
