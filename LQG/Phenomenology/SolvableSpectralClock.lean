import LQG.Phenomenology.SolvableSmallVolumeProbability
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Unitary positive-frequency clock and finite-rank volume escape
The spectral state lives in the actual Hilbert space L²(ℝ,dk), modulo
a.e. equality. We construct its unitary |p| time evolution, compute
its Hilbert matrix coefficients and obtain strong escape from *any*
finite-rank spectral observable. Symmetry under p↦−p can be imposed
without changing any assertion below; no pointwise wave-packet or
unbounded volume-moment hypothesis is used.
-/
namespace LQG.Phenomenology.SolvableProb
open LQG.Phenomenology.SpectralDomain MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace BigOperators
noncomputable section

abbrev State := Lp ℂ 2 (volume : Measure ℝ)
def multiplier (t p : ℝ) := branch t |p|

theorem mult_unit (t p : ℝ) : ‖multiplier t p‖=1:=unit_branch _ _

theorem mult_cont (t : ℝ) : Continuous (multiplier t) :=
  (continuous_iff_continuousAt.mpr (fun p=>(branch_analytic t p trivial).continuousAt)).comp continuous_abs

theorem evolved_mem (t : ℝ) (f : State) : MemLp (fun p=>multiplier t p*f p) 2 volume :=
  (Lp.memLp f).congr_norm ((mult_cont t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall (fun p=>by simp [norm_mul,mult_unit]))

def evolve (t : ℝ) (f : State) : State := (evolved_mem t f).toLp _

theorem evolve_ae (t : ℝ) (f : State) :
    (evolve t f : ℝ→ℂ) =ᵐ[volume] fun p=>multiplier t p*f p := (evolved_mem t f).coeFn_toLp

theorem evolve_norm (t : ℝ) (f : State) : ‖evolve t f‖=‖f‖ := by
  rw [evolve,Lp.norm_toLp,Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae ((evolved_mem t f).aestronglyMeasurable) (Lp.aestronglyMeasurable f)
  exact Eventually.of_forall (fun p=>by simp [norm_mul,mult_unit])

theorem evolve_zero (f : State) : evolve 0 f=f := by
  apply Lp.ext
  filter_upwards [evolve_ae 0 f] with p h
  simp [h,multiplier,branch]

theorem evolve_comp (s t : ℝ) (f : State) : evolve s (evolve t f)=evolve (s+t) f := by
  apply Lp.ext
  filter_upwards [evolve_ae s (evolve t f),evolve_ae t f,evolve_ae (s+t) f] with p h h' h''
  rw [h,h',h'']
  unfold multiplier branch
  rw [←mul_assoc,←Complex.exp_add]
  congr 2
  push_cast;ring

theorem evolve_add (t : ℝ) (f g : State) : evolve t (f+g)=evolve t f+evolve t g := by
  apply Lp.ext
  filter_upwards [evolve_ae t (f+g),Lp.coeFn_add f g,evolve_ae t f,evolve_ae t g,
    Lp.coeFn_add (evolve t f) (evolve t g)] with p h1 h2 h3 h4 h5
  simp only [Pi.add_apply] at *
  rw [h1,h2,h5,h3,h4,mul_add]

theorem evolve_smul (t : ℝ) (z : ℂ) (f : State) : evolve t (z • f)=z • evolve t f := by
  apply Lp.ext
  filter_upwards [evolve_ae t (z•f),Lp.coeFn_smul z f,evolve_ae t f,Lp.coeFn_smul z (evolve t f)]
    with p h1 h2 h3 h4
  simp only [Pi.smul_apply,smul_eq_mul] at *
  rw [h1,h2,h4,h3]
  ring

/-- Unitary in spectral time; the generator is multiplication by |p|,
and the usual scalar-clock parameter is t=√(12πG)φ. -/
def clock (t : ℝ) : State ≃ₗᵢ[ℂ] State where
  toFun := evolve t
  invFun := evolve (-t)
  left_inv f := by rw [evolve_comp,neg_add_cancel,evolve_zero]
  right_inv f := by rw [evolve_comp,add_neg_cancel,evolve_zero]
  map_add' := evolve_add t
  map_smul' := evolve_smul t
  norm_map' := evolve_norm t

theorem state_l2 (f : State) : SpectralL2 f :=
  ⟨(Lp.aestronglyMeasurable f),(memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)⟩

theorem bra_l2 (g : State) : SpectralL2 (fun p=>conj (g p)) := by
  refine ⟨Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g),?_⟩
  simpa only [Complex.norm_conj] using (state_l2 g).square

theorem matrix_coefficient (g f : State) (t : ℝ) :
    inner ℂ g (clock t f) = amp (fun p=>conj (g p)*f p) t := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [evolve_ae t f] with p hp
  change inner ℂ (g p) ((evolve t f) p)=_
  rw [RCLike.inner_apply,hp]
  unfold multiplier
  ring

theorem clock_weak_decay (g f : State) :
    Tendsto (fun t=>inner ℂ g (clock t f)) atTop (𝓝 0) ∧
    Tendsto (fun t=>inner ℂ g (clock t f)) atBot (𝓝 0) := by
  simp_rw [matrix_coefficient]
  exact amp_both (paired_integrable (state_l2 f) (bra_l2 g))

/-- Strong norm escape from any finite-dimensional subspace, e.g. the
span of all physical volume eigenvectors below a fixed cutoff. -/
theorem finite_rank_escape (V : Submodule ℂ State) [FiniteDimensional ℂ V] (f : State) :
    Tendsto (fun t=>V.starProjection (clock t f)) atTop (𝓝 0) ∧
    Tendsto (fun t=>V.starProjection (clock t f)) atBot (𝓝 0) := by
  let e:=stdOrthonormalBasis ℂ V
  have hv (t : ℝ) : V.starProjection (clock t f)=
      ∑i,inner ℂ (e i : State) (clock t f) • (e i : State) := by
    change ((V.orthogonalProjectionOnto (clock t f)):State)=_
    rw [e.orthogonalProjectionOnto_apply_eq_sum]
    simp
  simp_rw [hv]
  constructor
  · simpa using tendsto_finsetSum Finset.univ (fun i _=>(clock_weak_decay (e i : State) f).1.smul_const (e i : State))
  · simpa using tendsto_finsetSum Finset.univ (fun i _=>(clock_weak_decay (e i : State) f).2.smul_const (e i : State))

end
end LQG.Phenomenology.SolvableProb

#print axioms LQG.Phenomenology.SolvableProb.clock
#print axioms LQG.Phenomenology.SolvableProb.finite_rank_escape
