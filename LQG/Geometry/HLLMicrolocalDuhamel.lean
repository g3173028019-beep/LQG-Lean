import LQG.Geometry.HLLChronologicalMeasurement
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue

/-! Actual strong (not norm-differentiable) unitary comparison used in
the original HLL regular-core microlocal proof. The physical generator
is applied only to the finite-test comparison path, never to a
norm-small uncontrolled output. -/
namespace LQG.Geometry.HLLMicrolocalDuhamel
open Filter Set
open scoped Topology
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Strongly continuous isometries also carry norm-convergent varying
vectors to the correct limit; no operator-norm continuity is needed. -/
theorem strong_apply_tendsto {α : Type} {l : Filter α}
    (W : α→H ≃ₗᵢ[ℂ] H) (W0 : H ≃ₗᵢ[ℂ] H)
    (v : α→H) (v0 : H)
    (hW : Tendsto (fun t=>W t v0) l (𝓝 (W0 v0)))
    (hv : Tendsto v l (𝓝 v0)) :
    Tendsto (fun t=>W t (v t)) l (𝓝 (W0 v0)) := by
  rw [Metric.tendsto_nhds] at hW hv ⊢
  intro e he
  filter_upwards [hW (e/2) (by positivity),hv (e/2) (by positivity)] with t ht hv'
  calc
    dist (W t (v t)) (W0 v0) ≤ dist (W t (v t)) (W t v0)+dist (W t v0) (W0 v0) :=
      dist_triangle _ _ _
    _ = dist (v t) v0+dist (W t v0) (W0 v0) := by rw [(W t).isometry.dist_eq]
    _ < e := by linarith

/-- Product derivative for a strongly continuous family of unitaries.
The second derivative hypothesis is only the action on the single
current finite comparison vector, exactly the Stone-domain statement
used for the true original physical Hamiltonian. -/
theorem strong_product_derivative (W : ℝ→H ≃ₗᵢ[ℂ] H)
    (v : ℝ→H) (s : ℝ) (a b : H)
    (hW : ∀ z : H, ContinuousAt (fun t=>W t z) s)
    (hv : HasDerivAt v a s)
    (hfixed : HasDerivAt (fun t=>W t (v s)) b s) :
    HasDerivAt (fun t=>W t (v t)) (W s a+b) s := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have hvar : Tendsto (fun t => W t (slope v s t)) (𝓝[≠] s) (𝓝 (W s a)) :=
    strong_apply_tendsto W (W s) (slope v s) a
      ((hW a).tendsto.mono_left nhdsWithin_le_nhds) hv.tendsto_slope
  have hsum := hvar.add hfixed.tendsto_slope
  apply hsum.congr'
  filter_upwards [] with t
  simp only [slope,vsub_eq_sub,RCLike.real_smul_eq_coe_smul (K:=ℂ),map_sub,map_smul]
  rw [← smul_add]
  congr 1
  abel

/-- Compare the actual full HLL unitary U on a freely evolving
comparison finite-test vector w(t), with no assertion of a common
operator domain for arbitrary evolved physical states. Local root
actions T,U are summed only on these actual comparison vectors. -/
theorem core_duhamel (W : ℝ→H ≃ₗᵢ[ℂ] H)
    (w : ℝ→H) (A B : ℝ→H) (T ħ ε : ℝ)
    (hT : 0≤T) (hh : 0<ħ) (hε : 0≤ε)
    (hstrong : ∀ s z, ContinuousAt (fun t=>W t z) s)
    (hw : ∀ s∈Icc 0 T, HasDerivAt w ((-Complex.I/(ħ:ℂ)) • B s) s)
    (hStone : ∀ s∈Icc 0 T,
      HasDerivAt (fun t=>W t (w s)) ((Complex.I/(ħ:ℂ)) • W s (A s)) s)
    (hres : ∀ s∈Icc 0 T, ‖A s-B s‖≤ε) :
    ‖W T (w T)-W 0 (w 0)‖≤T*ε/ħ := by
  have hD (s : ℝ) (hs : s∈Icc 0 T) : HasDerivAt (fun t=>W t (w t))
      ((Complex.I/(ħ:ℂ)) • W s (A s-B s)) s := by
    have h := strong_product_derivative W w s _ _ (hstrong s) (hw s hs) (hStone s hs)
    convert h using 1
    rw [map_sub,map_smul,smul_sub]
    rw [neg_div,neg_smul]
    abel
  have hD' : ∀ s∈Icc 0 T, HasDerivWithinAt (fun t => W t (w t))
      ((Complex.I/(ħ:ℂ)) • W s (A s-B s)) (Icc 0 T) s :=
    fun s hs => (hD s hs).hasDerivWithinAt
  have hbound : ∀ s∈Ico 0 T, ‖(Complex.I/(ħ:ℂ)) • W s (A s-B s)‖≤ε/ħ := by
    intro s hs
    rw [norm_smul,LinearIsometryEquiv.norm_map,norm_div,Complex.norm_I,
      Complex.norm_real,Real.norm_of_nonneg hh.le,one_div]
    exact (mul_le_mul_of_nonneg_left (hres s ⟨hs.1,hs.2.le⟩) (inv_nonneg.mpr hh.le)).trans_eq
      (by ring)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hD' hbound T (right_mem_Icc.mpr hT)
  convert h using 1 <;> ring


open Finset LQG.Geometry.HLLChronologicalMeasurement

/-- Actual physical HLL generator is the finite sum of its original
positive local roots on the true finite-test path. The smooth local
proxy roots are proof auxiliaries; the mismatch sums over all sites,
with norm bound paid by each actual full-output local action. -/
theorem local_root_sum_duhamel {V : Type} [Fintype V] [DecidableEq V]
    (W : ℝ→H ≃ₗᵢ[ℂ] H) (w : ℝ→H) (root proxy : V→ℝ→H)
    (T ħ : ℝ) (ε : V→ℝ) (hT : 0≤T) (hh : 0<ħ) (hε : ∀ v,0≤ε v)
    (hstrong : ∀ s z, ContinuousAt (fun t=>W t z) s)
    (hw : ∀ s∈Icc 0 T, HasDerivAt w ((-Complex.I/(ħ:ℂ)) • (∑ v,proxy v s)) s)
    (hStone : ∀ s∈Icc 0 T,
      HasDerivAt (fun t=>W t (w s)) ((Complex.I/(ħ:ℂ)) • W s (∑ v,root v s)) s)
    (hres : ∀ s∈Icc 0 T, ∀ v, ‖root v s-proxy v s‖≤ε v) :
    ‖W T (w T)-W 0 (w 0)‖≤T*(∑ v,ε v)/ħ := by
  apply core_duhamel W w (fun s=>∑ v,root v s) (fun s=>∑ v,proxy v s) T ħ _
    hT hh (sum_nonneg fun v _=>hε v) hstrong hw hStone
  intro s hs
  rw [← sum_sub_distrib]
  exact (norm_sum_le _ _).trans (sum_le_sum (fun v _=>hres s hs v))

/-- Transfer the genuine local spectral-bin measurement probability
from the regular finite-test proxy to the unmodified true trajectory.
It never applies a possibly unbounded local root to the difference. -/
theorem root_sum_spectral_transfer {V : Type} [Fintype V] [DecidableEq V]
    (W : ℝ→H ≃ₗᵢ[ℂ] H) (w : ℝ→H) (root proxy : V→ℝ→H)
    (T ħ : ℝ) (ε : V→ℝ) (hT : 0≤T) (hh : 0<ħ) (hε : ∀ v,0≤ε v)
    (hstrong : ∀ s z, ContinuousAt (fun t=>W t z) s)
    (hw : ∀ s∈Icc 0 T, HasDerivAt w ((-Complex.I/(ħ:ℂ)) • (∑ v,proxy v s)) s)
    (hStone : ∀ s∈Icc 0 T,
      HasDerivAt (fun t=>W t (w s)) ((Complex.I/(ħ:ℂ)) • W s (∑ v,root v s)) s)
    (hres : ∀ s∈Icc 0 T, ∀ v, ‖root v s-proxy v s‖≤ε v)
    (Q : Bin H) (δ : ℝ)
    (hbin : ‖good Q (W T (w T)) - W T (w T)‖≤δ) :
    ‖good Q (W 0 (w 0))-W 0 (w 0)‖≤δ+T*(∑ v,ε v)/ħ := by
  apply (bad_transfer Q (W 0 (w 0)) (W T (w T))).trans
  apply add_le_add hbin
  rw [norm_sub_rev]
  exact local_root_sum_duhamel W w root proxy T ħ ε hT hh hε hstrong hw hStone hres

#print axioms local_root_sum_duhamel
#print axioms root_sum_spectral_transfer

#print axioms strong_product_derivative
#print axioms core_duhamel
end
end LQG.Geometry.HLLMicrolocalDuhamel
