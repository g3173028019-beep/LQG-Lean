import LQG.Continuum.SurfaceProjection
import Mathlib.NumberTheory.ZetaValues
/-! Second, ordered limit: sum over spin after the fixed-mode cap/refinement
limit on a surface. The Gaussian Casimir tail gives absolute summability for
strictly positive heat time at any genus. Zero area is topology dependent. -/
noncomputable section
open Filter Real
open scoped Topology
namespace LQG.Continuum.MatrixClass
open Angular CenterResidue HanFace

theorem euler_bound (g k:ℕ) : 0≤eulerFactor g k ∧ eulerFactor g k≤(spinDimension k)^2 := by
  have hd:1≤ spinDimension k:=by unfold spinDimension;linarith only [Nat.cast_nonneg (α:=ℝ) k]
  have hi:0≤(spinDimension k)⁻¹:=inv_nonneg.mpr (by linarith)
  have hi':(spinDimension k)⁻¹≤1:=inv_le_one_of_one_le₀ hd
  have hi2:(spinDimension k)⁻¹^2≤1:=by simpa using pow_le_pow_left₀ hi hi' 2
  unfold eulerFactor
  exact ⟨by positivity,mul_le_of_le_one_right (sq_nonneg _)
    (by simpa using pow_le_pow_left₀ (sq_nonneg _) hi2 g)⟩

theorem heat_trace_summable (g:ℕ) {s:ℝ} (hs:0<s) : Summable (fun k:ℕ=>heatSector g k s) := by
  let r:=s/2
  have hr:0<r:=by dsimp [r];positivity
  have h2:=Real.summable_pow_mul_exp_neg_nat_mul 2 hr
  have h0:=Real.summable_pow_mul_exp_neg_nat_mul 0 hr
  have hB:Summable (fun k:ℕ=>2*((k:ℝ)^2*exp (-r*k)+exp (-r*k))) := by
    simpa only [pow_zero,one_mul,Pi.add_apply] using (h2.add h0).mul_left 2
  apply Summable.of_nonneg_of_le (fun k=>mul_nonneg (euler_bound g k).1 (exp_pos _).le) _ hB
  intro k
  have hk:0≤(k:ℝ):=Nat.cast_nonneg _
  have hc:(k:ℝ)≤(cas k:ℝ):=by unfold cas;push_cast;nlinarith
  have hE:exp (-s*((cas k:ℝ)/2))≤exp (-r*k):=by
    apply Real.exp_le_exp.mpr;dsimp [r];nlinarith only [mul_le_mul_of_nonneg_left hc hs.le]
  have hsq:(spinDimension k)^2≤2*((k:ℝ)^2+1):=by unfold spinDimension;nlinarith [sq_nonneg ((k:ℝ)-1)]
  calc heatSector g k s ≤ 2*((k:ℝ)^2+1)*exp (-r*k) :=
          mul_le_mul ((euler_bound g k).2.trans hsq) hE (exp_pos _).le (by positivity)
       _ = _ := by ring

theorem surface_ordered_limit {t:ℝ} (ht:t∈band) (g:ℕ) {s:ℝ} (hs:0<s) :
    (∀ C:ℕ,Tendsto (fun m:ℕ=>projectedSurface (t^3/4) m (wilsonProbe^2) ⌊s*(m:ℝ)⌋₊ g C) atTop
      (𝓝 (∑ k∈Finset.range C,(heatSector g k s:ℂ)))) ∧
    Tendsto (fun C:ℕ=>∑ k∈Finset.range C,(heatSector g k s:ℂ)) atTop
      (𝓝 ((∑' k:ℕ,heatSector g k s:ℝ):ℂ)) := by
  refine ⟨fun C=>projected_surface_heat ht g C hs.le,?_⟩
  simpa only [Function.comp_def,Complex.ofReal_sum] using
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (heat_trace_summable g hs).hasSum.tendsto_sum_nat)

theorem torus_zero_area (k:ℕ) : heatSector 1 k 0=1 := by
  have hd:spinDimension k≠0:=by unfold spinDimension;positivity
  unfold heatSector eulerFactor;simp [hd]

theorem genus_two_zero_area (k:ℕ) : heatSector 2 k 0=1/((k:ℝ)+1)^2 := by
  have hd:spinDimension k≠0:=by unfold spinDimension;positivity
  unfold heatSector eulerFactor
  change _=1/(spinDimension k)^2
  simp [hd];field_simp [hd]

theorem genus_two_partition :
    HasSum (fun k:ℕ=>heatSector 2 k 0) (Real.pi^2/6) := by
  simp_rw [genus_two_zero_area]
  have h := (hasSum_nat_add_iff' (f:=fun n:ℕ=>(1:ℝ)/(n:ℝ)^2) 1).mpr hasSum_zeta_two
  simpa using h

theorem torus_zero_area_diverges :
    Tendsto (fun C:ℕ=>∑ k∈Finset.range C,heatSector 1 k 0) atTop atTop := by
  simpa [torus_zero_area] using (tendsto_natCast_atTop_atTop (R:=ℝ))
#print axioms surface_ordered_limit
#print axioms genus_two_partition
#print axioms torus_zero_area_diverges
end LQG.Continuum.MatrixClass
