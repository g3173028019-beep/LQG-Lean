import LQG.Phenomenology.HybridMSOriginalOddBoundedMapRepair
import LQG.Phenomenology.HybridMSOriginalInverseRowRepair
import LQG.Phenomenology.HybridMSOriginalParityInverseRepair
import Mathlib.Analysis.PSeries

/-! Actual total parity charge on the original inverse-boundary source.
The constant reduced column is handled by the Hilbert edge current,
not by treating that non-square-summable column as a geometry vector. -/
namespace LQG.Phenomenology.HybridMSOriginalChargeConnectionRepair
open HybridMSOriginalEnergyRepair (Geo)
open HybridMSOriginalCompactMapRepair (geo_summable)
open HybridMSOriginalOddBoundedMapRepair (probe MfromEdge)
open HybridMSOriginalInverseRowRepair (K a b a_pos b_pos actual_K_row)
open HybridMSOriginalNeutralRepair (Y)
open HybridMSOriginalParityInverseRepair (totalCharge)
open scoped ENNReal InnerProductSpace Topology BigOperators
open Filter
local instance : Fact (1≤(2:ℝ≥0∞)) := ⟨by norm_num⟩
set_option maxHeartbeats 400000

noncomputable def current (c : ℝ) (w : Geo) (n : ℕ) : ℂ := (b c n:ℂ)*w n

/-- A convergent physical edge current on the true Hilbert geometry
must have zero limit: any nonzero limiting constant would force a
harmonic square-norm divergence. -/
theorem actual_current_limit_zero (c : ℝ) (hc : 0<c) (w : Geo) (L : ℂ)
    (hl : Tendsto (current c w) atTop (𝓝 L)) : L=0 := by
  by_contra hL
  have hpos : 0<‖L‖ := norm_pos_iff.mpr hL
  have hnlim : Tendsto (fun n=>‖current c w n‖) atTop (𝓝 ‖L‖) := hl.norm
  have hev := (tendsto_order.1 hnlim).1 (‖L‖/2) (by linarith)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hev
  let A : ℝ := (‖L‖/2)^2/c
  have hA : 0<A := div_pos (sq_pos_of_pos (by positivity)) hc
  have hs := (summable_nat_add_iff N).mpr (geo_summable w)
  have hs' : Summable (fun n : ℕ => A*(1/(((n+N:ℕ):ℝ)+1))) := by
    apply hs.of_nonneg_of_le (fun n=>by positivity)
    intro n
    let k := n+N
    have hsq := pow_le_pow_left₀ (by positivity : 0≤‖L‖/2) (le_of_lt (hN k (by dsimp [k];omega))) 2
    rw [current,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (b_pos c k hc).le,mul_pow,b,Real.sq_sqrt (by positivity)] at hsq
    have he : (‖L‖/2)^2 ≤ c*((k:ℝ)+1)*‖w k‖^2 := by
      exact hsq.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith : (k:ℝ)+1/2≤(k:ℝ)+1) hc.le) (sq_nonneg _))
    change A*(1/((k:ℝ)+1))≤‖w k‖^2
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity : 0<(k:ℝ)+1)).2
    unfold A
    apply (div_le_iff₀ hc).2
    convert he using 1 <;> ring
  have hh : Summable (fun n : ℕ => 1/(((n+N:ℕ):ℝ)+1)) := by
    have h := hs'.mul_left A⁻¹
    simpa only [←mul_assoc,inv_mul_cancel₀ hA.ne',one_mul] using h
  have hh' : Summable (fun n : ℕ => 1/((n+(N+1):ℕ):ℝ)) := by
    convert hh using 1
    funext n
    push_cast
    ring
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff (N+1)).mp hh')

/-- The actual original lower-volume normalization functional equals
the absolutely convergent total parity charge. The source condition is
the true square-root cross pairing written as its already proved
local adjoint row; there is no postulated parity normalization. -/
theorem actual_total_charge_from_edge (c D : ℝ) (hc : 0<c) (hD : 0<D)
    (w : Geo) (d : ℕ→ℂ) (hd : Summable d)
    (hsource : ∀ n : ℕ, K c D hc hD w (n+1) =
      (Y D (n+1):ℂ)⁻¹*(Complex.I*(Real.sqrt c:ℂ)*(Real.sqrt ((n+1:ℕ):ℝ):ℂ)*d (n+1))) :
    MfromEdge c w=totalCharge d := by
  have hstep : ∀ n : ℕ,current c w n-current c w (n+1)=
      Complex.I*(Real.sqrt c:ℂ)*d (n+1) := by
    intro n
    have h := hsource n
    rw [actual_K_row c D hc hD w _ (by omega),show n+1-1=n by omega] at h
    have ha : (a D (n+1):ℂ)≠0 := by exact_mod_cast (a_pos D (n+1) hD (by omega)).ne'
    have he : (Y D (n+1):ℂ)⁻¹*
        (Complex.I*(Real.sqrt c:ℂ)*(Real.sqrt ((n+1:ℕ):ℝ):ℂ)*d (n+1))
        =(a D (n+1):ℂ)*(Complex.I*(Real.sqrt c:ℂ)*d (n+1)) := by
      unfold a
      simp only [Complex.ofReal_mul,Complex.ofReal_inv]
      ring
    rw [he] at h
    exact mul_left_cancel₀ ha h
  have hsum : ∀ N : ℕ,current c w N =
      current c w 0-Complex.I*(Real.sqrt c:ℂ)*(∑ n ∈ Finset.range N,d (n+1)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have he := hstep N
      rw [ih] at he
      linear_combination -he
  have hs := ((summable_nat_add_iff 1).mpr hd).hasSum.tendsto_sum_nat
  have hlim : Tendsto (current c w) atTop
      (𝓝 (current c w 0-Complex.I*(Real.sqrt c:ℂ)*totalCharge d)) := by
    convert (hs.const_mul (Complex.I*(Real.sqrt c:ℂ))).const_sub (current c w 0) using 1
    · funext N
      exact hsum N
    · rfl
  have hzero := actual_current_limit_zero c hc w _ hlim
  have he := sub_eq_zero.mp hzero
  have hnorm : (Complex.I*(Real.sqrt c:ℂ))≠0 := mul_ne_zero Complex.I_ne_zero
    (by exact_mod_cast (Real.sqrt_pos.2 hc).ne')
  unfold MfromEdge
  rw [probe,lp.inner_single_left,RCLike.inner_apply,Complex.conj_ofReal]
  have hb : (Real.sqrt (c/2):ℂ)=b c 0 := by
    unfold b
    congr 1
    congr 1
    norm_num
    ring
  rw [hb]
  rw [show w 0*(b c 0:ℂ)=current c w 0 by unfold current;ring,he]
  rw [←mul_assoc,inv_mul_cancel₀ hnorm,one_mul]

#print axioms actual_current_limit_zero
#print axioms actual_total_charge_from_edge
end LQG.Phenomenology.HybridMSOriginalChargeConnectionRepair
