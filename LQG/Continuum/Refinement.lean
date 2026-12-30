import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic

/-! Bruno–Colafranceschi–Mele–Rovelli, arXiv:2603.16999v1 Theorems 5.1–5.2.
Two distinct results: the cofinal continuous-contraction step in the no-go proof;
a fully explicit one-holonomy SU(2) central distribution on finite characters,
not an existence claim for the EPRL amplitude or its continuum rigging map. -/
noncomputable section
open Filter Topology Polynomial
open scoped BigOperators
namespace LQG.Continuum.Refinement

section Strong
variable {ι j k r A B C : Type*} [Preorder ι] [Preorder j] [Preorder k] [Preorder r]
  [Nonempty ι] [IsDirectedOrder ι] [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace C] [T2Space C]
/-- Discrete gluing on matching refinements commutes with the strong limit.
The three Tendsto hypotheses are the cofinal matching subnet geometry in Lemma C.3;
the argument uses uniqueness of the glued limit, not convergence by definition. -/
theorem glue_of_strong_cofinal {a : j → A} {b : k → B} {c : r → C}
    {left : ι → j} {right : ι → k} {join : ι → r}
    {pair : A → B → C} {x : A} {y : B} {z : C}
    (hl : Tendsto left atTop atTop) (hr : Tendsto right atTop atTop)
    (hj : Tendsto join atTop atTop)
    (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 y))
    (hc : Tendsto c atTop (𝓝 z))
    (hpair : ContinuousAt (fun ab : A × B => pair ab.1 ab.2) (x,y))
    (hglue : ∀ i, c (join i) = pair (a (left i)) (b (right i))) : z = pair x y := by
  have hxy := (ha.comp hl).prodMk_nhds (hb.comp hr)
  have hlim : Tendsto (fun i => pair (a (left i)) (b (right i))) atTop (𝓝 (pair x y)) :=
    hpair.tendsto.comp hxy
  apply tendsto_nhds_unique (hc.comp hj)
  exact hlim.congr fun i => (hglue i).symm
end Strong

/-- Complex coefficients of a finite SU(2) character expansion. -/
abbrev Test := ℕ →₀ ℂ
/-- ∑ c_k χ_{k/2}(1); the central character dimension k+1 is fixed. -/
def delta (v : Test) : ℂ := v.sum (fun k c => c * (k+1 : ℂ))
def cut (N : ℕ) (v : Test) : ℂ := ∑ k ∈ Finset.range N, v k * (k+1 : ℂ)

theorem cut_exact (v : Test) (N : ℕ) (h : v.support ⊆ Finset.range N) :
    cut N v = delta v := by
  exact (Finsupp.sum_of_support_subset v h (fun k c => c * (k+1 : ℂ)) (by simp)).symm

theorem cut_eventually (v : Test) : ∀ᶠ N in atTop, cut N v = delta v := by
  filter_upwards [eventually_ge_atTop (v.support.sup id + 1)] with N hN
  apply cut_exact
  intro k hk
  have h : k ≤ v.support.sup id := Finset.le_sup (f := id) hk
  exact Finset.mem_range.mpr (by omega)

theorem cut_converges (v : Test) : Tendsto (fun N => cut N v) atTop (𝓝 (delta v)) :=
  tendsto_const_nhds.congr' (Filter.EventuallyEq.symm (cut_eventually v) : (fun _ => delta v) =ᶠ[atTop] (fun N => cut N v))

theorem central_character_identity (k : ℕ) :
    (Chebyshev.U ℝ k).eval 1 = (k : ℝ)+1 := by simp
theorem delta_single (k : ℕ) (c : ℂ) :
    delta (Finsupp.single k c) = c * (k+1 : ℂ) := by
  simp [delta, Finsupp.sum_single_index]

/-- Equality on each one-spin test would force coefficients k+1,
which no normalizable vector has. The test-function limit is not weak convergence
in the Hilbert-space topology. -/
theorem no_hilbert_vector : ¬ ∃ u : lp (fun _ : ℕ => ℂ) 2,
    ∀ k, u k = delta (Finsupp.single k 1) := by
  rintro ⟨u, hu⟩
  obtain ⟨k, hk⟩ := exists_nat_gt ‖u‖
  have h := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) u k
  rw [hu, delta_single, one_mul] at h
  have h' := (Complex.re_le_norm ((k:ℂ)+1)).trans h
  norm_num at h'
  linarith

/-- A positive rank-one cylinder-like form in this restricted flat-holonomy
sector: a concrete distributional example, not the 4D gravitational cylinder. -/
def rig (x y : Test) : ℂ := star (delta x) * delta y
def rigCut (N : ℕ) (x y : Test) : ℂ := star (cut N x) * cut N y
theorem rig_pointwise (x y : Test) :
    ∀ᶠ N in atTop, rigCut N x y = rig x y := by
  filter_upwards [cut_eventually x, cut_eventually y] with N hx hy
  simp [rigCut, rig, hx, hy]

theorem rig_positive (x : Test) : 0 ≤ (rig x x).re := by
  change 0 ≤ ((starRingEnd ℂ) (delta x) * delta x).re
  rw [← Complex.normSq_eq_conj_mul_self]
  exact Complex.normSq_nonneg _

#print axioms glue_of_strong_cofinal
#print axioms cut_converges
#print axioms no_hilbert_vector
#print axioms rig_pointwise
#print axioms rig_positive
end LQG.Continuum.Refinement
