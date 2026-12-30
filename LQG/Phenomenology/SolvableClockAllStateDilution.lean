import LQG.Phenomenology.SolvableClockDensityScattering
import LQG.Phenomenology.QuantumDensityJointLocalization

/-! # Strong scattering of the matter-density observable for every physical input
Density is bounded but not compact: its continuum band fills [0,1].
The result proved on the graph core extends in Hilbert norm using the
actual ℓ² volume basis and time-uniform contraction. Consequently every
fixed nonzero density threshold loses all Born weight at both ends of
scalar time. No finiteness of mean volume or scalar momentum is needed. -/
namespace LQG.Phenomenology.ClockReturn.Dilution
open LQG.Phenomenology.ClockReturn.Site LQG.Phenomenology.QuantumDensity LQG.Phenomenology.DensityVolume
open Complex Real Set Filter MeasureTheory Finset
open scoped Topology ENNReal
noncomputable section

def finiteCut (f:Hilb)(n:ℕ):Hilb:=∑j∈range n,(f j) • eye j

theorem cut_limit (f:Hilb):Tendsto (finiteCut f) atTop (𝓝 f):=by
  have h:HasSum (fun j:ℕ=>(f j) • eye j) f:=by
    apply (lp.hasSum_single ENNReal.ofNat_ne_top f).congr_fun;intro j
    rw [eye,←lp.single_smul];simp
  exact h.tendsto_sum_nat

theorem full_density_zero (V:PhysicalClock)(l:Filter ℝ)(h:∀i j,Tendsto (transition i j) l (𝓝 0))(f:Hilb):
    Tendsto (fun s=>dimensionlessDensity (V.evolve s f)) l (𝓝 0):=by
  let G (s:ℝ):Hilb→L[ℂ]Hilb:=dimensionlessDensity.comp (V.evolve s).toContinuousLinearMap
  have hG (s:ℝ)(u:Hilb):‖G s u‖≤‖u‖:=by
    apply (dimensionlessDensity.le_opNorm (V.evolve s u)).trans
    rw [(V.evolve s).norm_map]
    exact (mul_le_mul_of_nonneg_right bounded_density_op (norm_nonneg _)).trans_eq (one_mul _)
  have h1 (j:ℕ):Tendsto (fun s=>G s (eye j)) l (𝓝 0):=tendsto_zero_iff_norm_tendsto_zero.mpr (eigenvolume_density_limit V l h j)
  have hc (n:ℕ):Tendsto (fun s=>G s (finiteCut f n)) l (𝓝 0):=by
    have H:=tendsto_finsetSum (range n) (fun j _=>(h1 j).const_smul (f j))
    simpa only [finiteCut,map_sum,map_smul,smul_zero,sum_const_zero] using H
  change Tendsto (fun s=>G s f) l (𝓝 0)
  apply Metric.tendsto_nhds.mpr;intro e he
  obtain ⟨n,hn⟩:=(Metric.tendsto_nhds.mp (cut_limit f) (e/2) (by positivity)).exists
  have hfn:‖f-finiteCut f n‖<e/2:=by simpa [dist_eq_norm,norm_sub_rev] using hn
  filter_upwards [Metric.tendsto_nhds.mp (hc n) (e/2) (by positivity)] with s hs
  rw [dist_zero_right] at hs ⊢
  have hb:‖G s f-G s (finiteCut f n)‖≤‖f-finiteCut f n‖:=by rw [←map_sub];exact hG _ _
  have ht:=norm_add_le (G s f-G s (finiteCut f n)) (G s (finiteCut f n))
  rw [sub_add_cancel] at ht;linarith

theorem both_density_limits (V:PhysicalClock)(f:Hilb):
    Tendsto (fun s=>dimensionlessDensity (V.evolve s f)) atTop (𝓝 0) ∧
    Tendsto (fun s=>dimensionlessDensity (V.evolve s f)) atBot (𝓝 0):=
  ⟨full_density_zero V atTop (fun i j=>(individual_decay i j).1) f,
    full_density_zero V atBot (fun i j=>(individual_decay i j).2) f⟩

def alarm (u:Hilb)(hu:‖u‖=1)(δ:ℝ):ℝ:=(stateLaw u hu:Measure ℝ).real {t:ℝ|δ≤|t|}

theorem threshold_est (u:Hilb)(hu:‖u‖=1){δ:ℝ}(hδ:0<δ):alarm u hu δ≤‖dimensionlessDensity u‖^2/δ^2:=by
  have h:=mul_meas_ge_le_integral_of_nonneg (μ:=(stateLaw u hu:Measure ℝ))
      (Eventually.of_forall (fun t:ℝ=>sq_nonneg (t-0))) (moment_integrable u hu 0) (δ^2)
  rw [residual_moment] at h
  have he:{t:ℝ | δ^2≤(t-0)^2}={t:ℝ | δ≤|t|}:=by
    ext t;change δ^2≤(t-0)^2↔δ≤|t|;rw [sub_zero,←sq_abs t,sq_le_sq₀ hδ.le (abs_nonneg _)]
  rw [he,Complex.ofReal_zero,zero_smul,sub_zero] at h
  exact (le_div_iff₀ (sq_pos_of_pos hδ)).mpr (by simpa [alarm,mul_comm] using h)

theorem actual_density_alarm (V:PhysicalClock)(f:Hilb)(hf:‖f‖=1){δ:ℝ}(hδ:0<δ):
    let p:=fun s=>alarm (V.evolve s f) (((V.evolve s).norm_map f).trans hf) δ
    Tendsto p atTop (𝓝 0) ∧ Tendsto p atBot (𝓝 0):=by
  let g:=fun s=>dimensionlessDensity (V.evolve s f)
  have aux (l:Filter ℝ)(H:Tendsto g l (𝓝 0)):
      Tendsto (fun s=>alarm (V.evolve s f) (((V.evolve s).norm_map f).trans hf) δ) l (𝓝 0):=by
    apply squeeze_zero (fun _=>measureReal_nonneg) (fun _=>threshold_est _ _ hδ)
    simpa only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div] using (H.norm.pow 2).div_const (δ^2)
  exact ⟨aux _ (both_density_limits V f).1,aux _ (both_density_limits V f).2⟩

end
end LQG.Phenomenology.ClockReturn.Dilution
#print axioms LQG.Phenomenology.ClockReturn.Dilution.actual_density_alarm
