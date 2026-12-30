import LQG.Canonical.ChangingSpinHigherBorn
import LQG.Canonical.ChangingSpinUniqueLaw
/-! The physical bare-state energy probability cannot lie in ANY bounded
interval. This is stronger than an unbounded full Hamiltonian: it asserts
that the physical probe at the root sees arbitrarily large absolute
energies. It does not distinguish which tail is populated. Only bounded
continuous test functions are passed through the weak probability limit. -/
namespace LQG.Canonical.ChangingSpinTree.HighRay
noncomputable section
open MeasureTheory Filter Set
open scoped Topology

def clipped (n:ℕ) (s:ℝ) (hs:0≤s) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x=>(min |x| s)^(2*n))
    ((continuous_abs.min continuous_const).pow _) (s^(2*n)) (fun x=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (le_min (abs_nonneg _) hs) _)]
      exact pow_le_pow_left₀ (le_min (abs_nonneg _) hs) (min_le_right _ _) _)

theorem tail_clip (n:ℕ) (s t:ℝ) (hs:0≤s) :
    s^2*t^(2*n) ≤ s^2*clipped n s hs t + t^(2*(n+1)) := by
  change _ ≤ s^2*(min |t| s)^(2*n) + _
  have p := even_two.mul_right n
  have p1 := even_two.mul_right (n+1)
  rw [←p.pow_abs,←p1.pow_abs]
  by_cases hh : |t|≤s
  · rw [min_eq_left hh]; exact le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _)
  · have v := mul_le_mul_of_nonneg_right
       (pow_le_pow_left₀ hs (le_of_not_ge hh) 2) (pow_nonneg (abs_nonneg t) (2*n))
    have powid:|t|^2*|t|^(2*n)=|t|^(2*(n+1)) := by rw [←pow_add];ring_nf
    rw [powid] at v
    exact v.trans (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _)
      (pow_nonneg (le_min (abs_nonneg _) hs) _)))

theorem clip_moments (g:ℝ) (μ:ProbabilityMeasure ℝ) (u:Stieltjes g μ)
    (n:ℕ) (s:ℝ) (hs:0≤s) :
    s^2*‖packet g n‖^2 ≤ s^2*(∫t,clipped n s hs t ∂(μ:Measure ℝ))+‖packet g (n+1)‖^2 := by
  have lim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (cutoff_laws_converge g μ u) (clipped n s hs)
  apply ge_of_tendsto ((lim.const_mul (s^2)).add_const _)
  filter_upwards [moment_eventually g n,moment_eventually g (n+1)] with k h0 h1
  rw [←h0,←h1]
  let m:Measure ℝ:=depthLaw g k
  have ik (f:ℝ→ℝ) : Integrable f m := FiniteBorn.law_integrable
    (eigen g (depthCut k)) (levels g (depthCut k)) _ f
  have bound := integral_mono (μ:=m) (ik _) (ik _) (tail_clip n s · hs)
  simp only [integral_add (ik _) (ik _),integral_const_mul] at bound
  exact bound

theorem no_compact_bare (g:ℝ) (μ:ProbabilityMeasure ℝ) (u:Stieltjes g μ) (R:ℕ) :
    0 < (μ:Measure ℝ) {t:ℝ| (R:ℝ)<|t|} := by
  by_contra! hz
  have zero : (μ:Measure ℝ) {t:ℝ | (R:ℝ)<|t|}=0:=le_antisymm hz (zero_le _)
  have a : ∀ᵐt:ℝ ∂(μ:Measure ℝ), |t|≤(R:ℝ) := by
    rw [ae_iff];simpa [not_le] using zero
  obtain ⟨n,_,grow⟩:=true_power_unbounded g R
  let gap:=‖packet g n‖^2-(R:ℝ)^(2*n)
  have hg:0<gap:=sub_pos.mpr grow
  let M:=‖packet g (n+1)‖^2
  let s:=1+M/gap
  have hM:0≤M:=sq_nonneg _
  have h1:1≤s:=by dsimp [s];linarith only [div_nonneg hM hg.le]
  have hs:0≤s:=by linarith
  have em : (∫t,clipped n s hs t ∂(μ:Measure ℝ))≤(R:ℝ)^(2*n) := by
    calc
      _ ≤ (∫_:ℝ,(R:ℝ)^(2*n) ∂(μ:Measure ℝ)) := by
        apply integral_mono_ae ((clipped n s hs).integrable _) (integrable_const _)
        filter_upwards [a] with t ht
        exact pow_le_pow_left₀ (le_min (abs_nonneg _) hs) ((min_le_left _ _).trans ht) _
      _ = _ := by simp
  have b:= (clip_moments g μ u n s hs).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left em (sq_nonneg _)) _)
  have c:s^2*gap≤M:=by dsimp [gap,M];nlinarith only [b]
  have cs:s≤s^2:=by nlinarith only [mul_nonneg hs (sub_nonneg.mpr h1)]
  have e:s*gap=gap+M:=by dsimp [s];rw [add_mul,one_mul,div_mul_cancel₀ _ hg.ne']
  have f:= (mul_le_mul_of_nonneg_right cs hg.le).trans c
  rw [e] at f;linarith
#print axioms tail_clip
#print axioms clip_moments
#print axioms no_compact_bare
end
end LQG.Canonical.ChangingSpinTree.HighRay
