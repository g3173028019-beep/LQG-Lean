import LQG.Continuum.HanAbsoluteFromShapes
/-! Exact alternatives for the observable R of two cubes. Convergence
R→0 is not merely absence of a proof: it is equivalent to divergence
of the absolute reference partition along the same cutoffs. At the
other extreme R→1 iff the absolute reference tends to 1. No claim is
made about which branch the genuine interacting Han weights select. -/
noncomputable section
open Filter Real
open scoped Topology NNReal
namespace LQG.Continuum.HanCubeReadout
open HanBulk CenterResidue Pocket
private theorem products {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){h:ℝ≥0}(hp:0<h):
 ∀ᶠm:ℕ in atTop,∀k:ℕ,
 let C:=renBox k k k k m t g h;let r:=ratio k m 1 t g h
 1≤C ∧ 0<r ∧ r≤1 ∧ r*C≤1 ∧ 1≤r*C^16:=by
 filter_upwards [doubled_test ht nt g hp,reference_range ht nt g hp,compensated_even_floor ht nt g hp] with m trap range floor
 intro k
 let C:=renBox k k k k m t g h;let r:=ratio k m 1 t g h
 have c1:1≤C:=floor ..
 have cp:0<C:=zero_lt_one.trans_le c1
 have hs:k≤side k 1:=by dsimp [side];omega
 have rng:0<r ∧ r≤1:=range k _ _ _ _ hs hs hs hs
 have G:=trap k
 change log C≤ -log r ∧ -log r≤16*log C at G
 refine ⟨c1,rng.1,rng.2,(Real.log_nonpos_iff (mul_nonneg rng.1.le cp.le)).mp ?_,
    (Real.log_nonneg_iff (mul_pos rng.1 (pow_pos cp 16))).mp ?_⟩
 · rw [Real.log_mul rng.1.ne' cp.ne'];linarith only [G.1]
 · rw [Real.log_mul rng.1.ne' (pow_pos cp 16).ne',Real.log_pow];norm_num;linarith only [G.2]
theorem collapse_vs_divergence {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){h:ℝ≥0}(hp:0<h)
 (k cut:ℕ→ℕ)(cof:Tendsto cut atTop atTop):
 let C:=fun n=>renBox (k n) (k n) (k n) (k n) (cut n) t g h
 let r:=fun n=>ratio (k n) (cut n) 1 t g h
 Tendsto r atTop (𝓝 0) ↔ Tendsto C atTop atTop:=by
 intro C r
 have Q:=cof.eventually (products ht nt g hp)
 constructor
 · intro Z;apply tendsto_atTop.mpr;intro M
   let K:=max 1 M;have Kp:0<K:=lt_of_lt_of_le zero_lt_one (le_max_left ..)
   have ε:0<1/K^16:=by positivity
   filter_upwards [Z.eventually_lt_const ε,Q] with n small P
   have d:=P (k n)
   by_contra bad
   have cK:C n≤K:=(le_of_lt (lt_of_not_ge bad)).trans (le_max_right ..)
   have powle: (C n)^16≤K^16:=pow_le_pow_left₀ (zero_le_one.trans d.1) cK 16
   have too:r n*K^16<1:=(lt_div_iff₀ (pow_pos Kp _)).mp small
   exact (not_lt_of_ge d.2.2.2.2) ((mul_le_mul_of_nonneg_left powle d.2.1.le).trans_lt too)
 · intro large
   apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=r) tendsto_const_nhds (tendsto_inv_atTop_zero.comp large)
   · filter_upwards [Q] with n a;exact (a (k n)).2.1.le
   · filter_upwards [Q] with n a
     have P:=a (k n);have cp:0<C n:=zero_lt_one.trans_le P.1
     simpa [one_div] using (le_div_iff₀ cp).mpr P.2.2.2.1
theorem triviality_test {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){h:ℝ≥0}(hp:0<h)
 (k cut:ℕ→ℕ)(cof:Tendsto cut atTop atTop):
 let C:=fun n=>renBox (k n) (k n) (k n) (k n) (cut n) t g h
 let r:=fun n=>ratio (k n) (cut n) 1 t g h
 Tendsto r atTop (𝓝 1) ↔ Tendsto C atTop (𝓝 1):=by
 intro C r;have Q:=cof.eventually (products ht nt g hp)
 constructor
 · intro one
   have inv:Tendsto (fun n=>(r n)⁻¹) atTop (𝓝 1):=by simpa using one.inv₀ (by norm_num:(1:ℝ)≠0)
   apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds inv
   · filter_upwards [Q] with n a;exact (a (k n)).1
   · filter_upwards [Q] with n a
     have P:=a (k n);simpa [one_div,mul_comm] using (le_div_iff₀ P.2.1).mpr (by simpa [mul_comm] using P.2.2.2.1)
 · intro one
   have inv:Tendsto (fun n=>((C n)^16)⁻¹) atTop (𝓝 1):=by
     simpa using (one.pow 16).inv₀ (by simp : (1:ℝ)^16≠0)
   apply tendsto_of_tendsto_of_tendsto_of_le_of_le' inv tendsto_const_nhds
   · filter_upwards [Q] with n a
     have P:=a (k n);have cp:0<(C n)^16:=pow_pos (zero_lt_one.trans_le P.1) _
     simpa [one_div] using (div_le_iff₀ cp).mpr P.2.2.2.2
   · filter_upwards [Q] with n a;exact (a (k n)).2.2.1
#print axioms collapse_vs_divergence
#print axioms triviality_test
end LQG.Continuum.HanCubeReadout
