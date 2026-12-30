import LQG.Canonical.WilsonVacuumMoments
import Mathlib.MeasureTheory.Function.L2Space

/-! The multiplication estimator on the cylindrical constant vacuum is
already unbounded in L² as the physical area shrinks; subtracting even a
scale-dependent scalar cannot restore strong convergence. This is a statement
about the naive local Wilson-square observable, not all quantum Hamiltonians. -/
noncomputable section
namespace LQG.Canonical.Plaquette
open LQG.Kinematics.Graph LQG.Continuum.MatrixClass MeasureTheory Filter Topology

def centeredFunction (S c : ℝ) : C(SU2,ℝ) :=
  ⟨fun g=>deficit g S-c,by
    simp only [deficit,measured_half]
    exact ((continuous_const.sub continuous_su2HalfTr).div_const _).sub continuous_const⟩

def onVacuum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω→SU2}
    (hf : MeasurePreserving f μ H) (S c : ℝ) : Lp ℝ 2 μ :=
  Lp.compMeasurePreserving f hf (ContinuousMap.toLp 2 H ℝ (centeredFunction S c))

theorem vacuum_representative {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω→SU2}
    (hf : MeasurePreserving f μ H) (S c : ℝ) :
    onVacuum hf S c =ᵐ[μ] fun x=>deficit (f x) S-c :=
  (Lp.coeFn_compMeasurePreserving _ hf).trans
    (hf.quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) H (centeredFunction S c)))

theorem vacuum_norm_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω→SU2}
    (hf : MeasurePreserving f μ H) (S c : ℝ) :
    ‖onVacuum hf S c‖^2=((S^2)⁻¹-c)^2+((S^2)⁻¹)^2/4 := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def,←face_centered hf S c]
  apply integral_congr_ae
  filter_upwards [vacuum_representative hf S c] with x h
  simp [h,Real.norm_eq_abs,sq_abs]

def cubicVacuum (c : ℕ→ℝ) (n : ℕ) : Lp ℝ 2 Cubic.μ :=
  onVacuum (Cubic.face_law.comp (Cubic.marginal n)) ((4:ℝ)⁻¹^n) (c n)

theorem cubic_norm (c : ℕ→ℝ) (n : ℕ) :
    ‖cubicVacuum c n‖^2=((16:ℝ)^n-c n)^2+(256:ℝ)^n/4 := by
  rw [cubicVacuum,vacuum_norm_sq,←face_centered (Cubic.face_law.comp (Cubic.marginal n))]
  exact cubic_moment n (c n)

theorem cubic_no_strong_limit (c : ℕ→ℝ) :
    ¬∃ X:Lp ℝ 2 Cubic.μ,Tendsto (cubicVacuum c) atTop (𝓝 X) := by
  rintro ⟨X,h⟩
  have div : Tendsto (fun n:ℕ=>(256:ℝ)^n/4) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1<(256:ℝ))).atTop_div_const (by norm_num)
  have big : Tendsto (fun n:ℕ=>‖cubicVacuum c n‖^2) atTop atTop :=
    tendsto_atTop_mono (fun n=>by rw [cubic_norm]; linarith [sq_nonneg ((16:ℝ)^n-c n)]) div
  exact not_tendsto_nhds_of_tendsto_atTop big _ (h.norm.pow 2)

#print axioms vacuum_norm_sq
#print axioms cubic_no_strong_limit
end LQG.Canonical.Plaquette
