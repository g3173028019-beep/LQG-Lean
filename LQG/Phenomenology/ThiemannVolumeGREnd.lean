import LQG.Phenomenology.ThiemannVolumeActualWall
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # The GR end of the physical Fourier chart
The trigonometric holonomy coordinate approaches the GR puncture
exponentially. Finite mean volume consequently forces the spatial
profile, relative to its limiting value, to decay faster than every
inverse power of x. -/
namespace LQG.Phenomenology.ThiemannQuantum
open LQG.Phenomenology.FlatFLRW LQG.Phenomenology.QuantumDensity LQG.Phenomenology.TRFourier
open MeasureTheory Filter Set Real
open scoped Topology
noncomputable section
local instance :Fact (0<Real.pi):=⟨Real.pi_pos⟩

theorem gr_end_bound (M:Model)(t:ℝ):|physicalB M true t-π|≤(2/M.γ)*exp (-t):=by
  have p:0<M.γ*cosh t:=mul_pos M.γ_pos (cosh_pos t)
  have a:=Real.arctan_inv_of_pos p
  have w:=arctan_contract (M.γ*cosh t)⁻¹ 0
  rw [arctan_zero,sub_zero,sub_zero,abs_of_pos (inv_pos.mpr p)] at w
  have C:exp t≤2*cosh t:=by rw [Real.cosh_eq];linarith [exp_pos (-t)]
  calc |physicalB M true t-π|=|arctan (M.γ*cosh t)⁻¹|:=by rw [a];simp only [physicalB,ite_true];rw [show π/2+arctan (M.γ*cosh t)-π= -(π/2-arctan (M.γ*cosh t)) by ring,abs_neg]
       _≤_:=w.trans (by
         rw [Real.exp_neg,←div_eq_mul_inv,inv_eq_one_div,div_div,div_le_div_iff₀ p (mul_pos M.γ_pos (exp_pos _))]
         nlinarith only [mul_le_mul_of_nonneg_left C M.γ_pos.le])

theorem power_decay_of_finite_volume (M:Model)(g:Hilb)(n:ℕ):
    Tendsto (fun t:ℝ=>(t:ℂ)^n*(wave g (physicalB M true t)-wave g π)) atTop (𝓝 0):=by
  let C:=32*(2/M.γ)*‖g‖^2
  have Cn:0≤C:=by dsimp [C];positivity [M.γ_pos]
  have L:Tendsto (fun t:ℝ=>C*(t^(2*n)*exp (-t))) atTop (𝓝 0):=by simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2*n)).const_mul C)
  have E:Tendsto (fun t:ℝ=>(2/M.γ)*exp (-t)) atTop (𝓝 0):=by simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (2/M.γ))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) _ (show Tendsto (fun t:ℝ=>sqrt (C*(t^(2*n)*exp (-t)))) atTop (𝓝 0) by simpa using L.sqrt)
  filter_upwards [E.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop (0:ℝ)] with t et ht
  have D:=eval_gap ((gr_end_bound M t).trans et.le)
  have W:=norm_inner_le_norm (𝕜:=ℂ) (evaluation (physicalB M true t)-evaluation π) g
  rw [inner_sub_left] at W
  change ‖wave g (physicalB M true t)-wave g π‖≤_ at W
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht]
  apply Real.le_sqrt_of_sq_le
  have N:=pow_le_pow_left₀ (norm_nonneg _) W 2
  rw [mul_pow] at N
  have D2:=D.trans (mul_le_mul_of_nonneg_left (gr_end_bound M t) (by norm_num))
  have N2:=N.trans (mul_le_mul_of_nonneg_right D2 (sq_nonneg ‖g‖))
  rw [mul_pow,←pow_mul]
  calc
    _≤t^(n*2)*((32*((2/M.γ)*exp (-t)))*‖g‖^2):=mul_le_mul_of_nonneg_left N2 (pow_nonneg ht _)
    _=_:=by dsimp [C];rw [Nat.mul_comm n 2];ring

theorem finite_gr_limit (M:Model)(b s:ℝ)(h:volumeMeanFinite (actualTape (globalField M b s))):
    ∃c:ℂ,∀n:ℕ,Tendsto (fun t:ℝ=>(t:ℂ)^n*(bandProfile b true s t-c)) atTop (𝓝 0):=by
  let F:=globalField M b s
  let g:=energyVector (actualTape F) h
  refine ⟨coeff F 0+wave g π,fun n=>?_⟩
  have e:=synthesis_ae (global_L2 M b s) (all_coeff_summable (global_even M b s) h)
  have eq:EqOn (synthesis F) F regularSet:=MeasureTheory.Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae e) regular_open (synthesis F).continuous.continuousOn (global_cont_regular M b s)
  apply (power_decay_of_finite_volume M g n).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  have v:=eq (cchar_ne_one (inside_regular M true t))
  rw [synthesis_values (global_even M b s) h,physical_angular_wave (actualTape F) h] at v
  have j:=exact_wall_chart M b s true ht (Or.inl rfl)
  change _=globalField M b s _ at v
  rw [←j,←v];dsimp [g];ring

end
end LQG.Phenomenology.ThiemannQuantum
#print axioms LQG.Phenomenology.ThiemannQuantum.finite_gr_limit
