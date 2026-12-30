import LQG.Canonical.ChangingSpinBulkLimit
import LQG.Canonical.ChangingSpinCavityHilbertData
import LQG.Canonical.ChangingSpinEssentialSA
/-! Mathlib bridge (the restored project must recheck this file).
Identify the real ordered-field model with the physical signed real
coefficients, *not* just their magnitudes. Separately, any quadratic
bound on the original Finsupp core is equivalent to the same bound on
the closed graph. This last functional-analytic step uses continuity in
the graph norm, never pointwise convergence of an unbounded Hamiltonian.
The remaining finite Finsupp-to-cone sum identification is not assumed
as a theorem here. -/
namespace LQG.Canonical.ChangingSpinTree.FormRealization
noncomputable section
open HilbertCavity SpinForm
open scoped InnerProductSpace Topology
def roots : Roots J where
  magnitude q:=Real.sqrt (q:ℝ)
  square:=by intro q h;exact Real.sq_sqrt (by exact_mod_cast h)
  nonneg:=by intro q _;exact Real.sqrt_nonneg _
theorem root_arch:archimedean ℝ:=fun x=>exists_nat_gt x
theorem onsite_eq (t:ℕ):onSite roots t=Real.sqrt (spinS (t+1)*(spinS (t+1)+1)):=by
  change Real.sqrt ((cas (t+1):ℚ):ℝ)=_
  congr 1;push_cast [cas,spinS];ring
theorem signs (s:ℕ):hopS s true≤0 ∧ 0≤hopS s false:=by
  have w:(ShellRates.omega s:ℝ)≤0:=by rw [omega_cast];split <;>norm_num
  have neg:0≤ -(ShellRates.omega s:ℝ):=neg_nonneg.mpr w
  have den:0≤Real.sqrt ((ShellRates.eta s:ℝ)*((ShellRates.eta s:ℝ)+1))/
      (2*Real.sqrt (2*(ShellRates.eta s:ℝ)+1)):=by positivity
  constructor
  · simp only [hopS,ite_true];exact mul_nonpos_of_nonneg_of_nonpos den (mul_nonpos_of_nonpos_of_nonneg w (Real.sqrt_nonneg _))
  · simp only [hopS,Bool.false_eq_true,ite_false]
    exact mul_nonneg den (mul_nonneg neg (Real.sqrt_nonneg _))
theorem signed_eq(t:ℕ)(b:Bool):signed roots t b=hopS (t+1) b:=by
  have e:=congrArg Real.sqrt (square_real (t+1) b)
  rw [Real.sqrt_sq_eq_abs] at e
  cases b with
  | false=>
    rw [abs_of_nonneg (signs _).2] at e
    exact e.symm
  | true=>
    rw [abs_of_nonpos (signs _).1] at e
    change -Real.sqrt (ShellRates.rate (t+1) true:ℝ)=_;rw [←e];ring
theorem finite_thresholds(g:ℝ):
    ((∃c,boundC roots g c true) ↔ 2≤g) ∧ ((∃c,boundC roots g c false) ↔ g≤ -2):=
  ⟨complex_below_iff roots root_arch g,complex_above_iff roots root_arch g⟩
theorem lower_closed_iff_core(g c:ℝ):
    (∀x y:H,(x,y)∈G g→c*‖x‖^2≤(inner ℂ x y).re) ↔
      (∀f:Word→₀ℂ,c*‖synth f‖^2≤(inner ℂ (synth f) (vertex g f)).re):=by
  constructor
  · intro h f;exact h _ _ ((G_spec g _).mpr (subset_closure ⟨f,rfl⟩))
  · intro h x y xy
    have closed:IsClosed {p:H×H|c*‖p.1‖^2≤(inner ℂ p.1 p.2).re}:=isClosed_le (by fun_prop) (by fun_prop)
    have incl: graph g⊆{p:H×H|c*‖p.1‖^2≤(inner ℂ p.1 p.2).re}:=by rintro _ ⟨f,rfl⟩;exact h f
    exact (closure_minimal incl closed) ((G_spec g _).mp xy)
theorem upper_closed_iff_core(g c:ℝ):
    (∀x y:H,(x,y)∈G g→(inner ℂ x y).re≤c*‖x‖^2) ↔
      (∀f:Word→₀ℂ,(inner ℂ (synth f) (vertex g f)).re≤c*‖synth f‖^2):=by
  constructor
  · intro h f;exact h _ _ ((G_spec g _).mpr (subset_closure ⟨f,rfl⟩))
  · intro h x y xy
    have closed:IsClosed {p:H×H|(inner ℂ p.1 p.2).re≤c*‖p.1‖^2}:=isClosed_le (by fun_prop) (by fun_prop)
    have incl: graph g⊆{p:H×H|(inner ℂ p.1 p.2).re≤c*‖p.1‖^2}:=by rintro _ ⟨f,rfl⟩;exact h f
    exact (closure_minimal incl closed) ((G_spec g _).mp xy)
#print axioms signed_eq
#print axioms lower_closed_iff_core
end
end LQG.Canonical.ChangingSpinTree.FormRealization
