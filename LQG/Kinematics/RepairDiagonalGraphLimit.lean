import LQG.Kinematics.DiagonalFluxDomain
import Mathlib.Analysis.Normed.Group.Tannery

/-! Square-summable physical Hilbert-basis rows: exact domains and strong
graph recovery under dominated frequency changes. Applied to the published
alternate fixed-background hybrid MS Hamiltonian, the occupation weights
sum omega_k n_k are uniformly comparable to the free energy on a regular
compact trajectory. This leaf does not assert the noncommuting quantum
background graph is preserved. -/
noncomputable section
namespace LQG.Kinematics.Diagonal
open Filter
open scoped Topology InnerProductSpace LinearPMap
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
variable (b : HilbertBasis ι ℂ H)

theorem domain_of_weight_majorization (v w : ι → ℝ) (C : ℝ)
    (h : ∀ i, ‖w i‖ ≤ C * ‖v i‖) :
    (op b v).domain ≤ (op b w).domain := by
  intro x hx
  rw [weighted_domain] at hx ⊢
  apply (hx.norm.const_mul C).mono
  intro i
  rw [norm_mul,Complex.norm_real,norm_mul,Complex.norm_real]
  calc
    ‖w i‖ * ‖b.repr x i‖ ≤ (C * ‖v i‖) * ‖b.repr x i‖ :=
      mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)
    _ = _ := by ring

theorem domains_of_comparable_weights (v w : ι → ℝ) (C D : ℝ)
    (h : ∀ i, ‖w i‖ ≤ C*‖v i‖) (h' : ∀ i, ‖v i‖ ≤ D*‖w i‖) :
    (op b w).domain = (op b v).domain :=
  le_antisymm (domain_of_weight_majorization b w v D h')
    (domain_of_weight_majorization b v w C h)

/-- A bound on every genuine spectral row implies a bound on the
full Hilbert output, not only on its finite spectral partial sums. -/
theorem norm_output_of_weight_majorization (v w : ι → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (h : ∀ i, ‖w i‖ ≤ C * ‖v i‖)
    (x : (op b v).domain) :
    ‖op b w ⟨x.val,domain_of_weight_majorization b v w C h x.property⟩‖
      ≤ C*‖op b v x‖ := by
  let y := op b w ⟨x.val,domain_of_weight_majorization b v w C h x.property⟩
  have hy (i : ι) : b.repr y i = (w i : ℂ)*b.repr x.val i := by
    simpa only [y,b.repr_apply_apply] using
      (coefficients b w ⟨x.val,domain_of_weight_majorization b v w C h x.property⟩ i)
  have hv (i : ι) : b.repr (op b v x) i = (v i : ℂ)*b.repr x.val i := by
    simpa only [b.repr_apply_apply] using coefficients b v x i
  have hlp : ‖b.repr y‖ ≤ ‖(C : ℝ) • b.repr (op b v x)‖ := by
    apply lp.norm_mono (by norm_num)
    intro i
    change ‖b.repr y i‖ ≤ ‖(C:ℝ) • b.repr (op b v x) i‖
    rw [hy,hv,norm_smul,Real.norm_of_nonneg hC,norm_mul,Complex.norm_real,norm_mul,Complex.norm_real]
    calc
      _ ≤ (C * ‖v i‖)*‖b.repr x.val i‖ :=
        mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)
      _ = _ := by ring
  simpa only [y,b.repr.norm_map,norm_smul,Real.norm_of_nonneg hC] using hlp

/-- Dominated convergence of actual full Hilbert-space graph rows. A single
weighted-domain vector supplies the summable bound. The limit is in Hilbert
norm, not a graph-norm derivative or a formal coefficient limit. -/
theorem strong_diagonal_row_limit {α : Type*} (l : Filter α)
    (v w : ι → ℝ) (wn : α → ι → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (x y z : H) (hy : Matches b w x y) (hz : Matches b v x z)
    (yn : α → H) (hyn : ∀ n, Matches b (wn n) x (yn n))
    (bound : ∀ n i, ‖wn n i - w i‖ ≤ C*‖v i‖)
    (conv : ∀ i, Tendsto (fun n => wn n i) l (𝓝 (w i))) :
    Tendsto yn l (𝓝 y) := by
  let d (n : α) := yn n-y
  have row (n : α) (i : ι) :
      inner ℂ (b i) (d n) = ((wn n i - w i : ℝ) : ℂ)*inner ℂ (b i) x := by
    change inner ℂ (b i) (yn n-y) = _
    rw [inner_sub_right,hyn n i,hy i,Complex.ofReal_sub,sub_mul]
  have hb : Summable (fun i => C^2*‖inner ℂ (b i) z‖^2) :=
    (b.summable_norm_inner_sq z).mul_left (C^2)
  have term (i : ι) :
      Tendsto (fun n => ‖inner ℂ (b i) (d n)‖^2) l (𝓝 0) := by
    simp_rw [row]
    have hc : Tendsto (fun n => ((wn n i-w i : ℝ) : ℂ)) l (𝓝 0) := by
      simpa only [Function.comp_def,sub_self,Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((conv i).sub_const (w i))
    simpa using (hc.mul_const (inner ℂ (b i) x)).norm.pow 2
  have hbound : ∀ᶠ n in l, ∀ i, ‖‖inner ℂ (b i) (d n)‖^2‖ ≤
      C^2*‖inner ℂ (b i) z‖^2 := by
    apply Eventually.of_forall
    intro n i
    rw [Real.norm_of_nonneg (sq_nonneg _),row,hz i,norm_mul,Complex.norm_real,norm_mul,Complex.norm_real]
    calc
      _ ≤ (C*‖v i‖*‖inner ℂ (b i) x‖)^2 := by
        gcongr
        exact bound n i
      _ = _ := by ring
  have hsum := tendsto_tsum_of_dominated_convergence
    (g := fun _ : ι => (0:ℝ)) hb term hbound
  have hnorm : Tendsto (fun n => ‖d n‖^2) l (𝓝 0) := by
    simpa only [b.tsum_norm_inner_sq,tsum_zero] using hsum
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [d,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero,Function.comp_def] using
    (Real.continuous_sqrt.tendsto (0:ℝ)).comp hnorm

#print axioms domain_of_weight_majorization
#print axioms domains_of_comparable_weights
#print axioms norm_output_of_weight_majorization
#print axioms strong_diagonal_row_limit
end LQG.Kinematics.Diagonal
