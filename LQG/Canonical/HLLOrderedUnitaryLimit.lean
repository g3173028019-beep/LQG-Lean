import LQG.Canonical.HLLNativeOuterResolvent
import Mathlib.Analysis.Normed.Algebra.Exponential

/-! Ordered finite-spin/Yosida quantum dynamics from the source
physical-root approximation note. Universal spectral functional
calculus, monotone closed forms and the compact-time self-adjoint
unitary convergence theorem are explicitly segregated from the
actual model proof and actual regulator construction. -/
namespace LQG.Canonical.HLLOrderedUnitaryLimit
open Filter Set
open scoped InnerProductSpace Topology LinearPMap
open LQG.Canonical.ReducedDustSpinCore LQG.Canonical.HLLNativeFiniteWords
open LQG.Canonical.ReducedDustGramOperator LQG.Canonical.ReducedDustHilbertOperators
open LQG.Canonical.ReducedDustActualPositiveHamiltonian
open LQG.Canonical.HLLClosedGraphCutLimit LQG.Canonical.HLLRectangularResolvent
open LQG.Canonical.HLLRectangularSpectralRegulators LQG.Canonical.HLLOrderedFormLimit
open LQG.Canonical.HLLNativeOuterResolvent
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {I V : Type*} [Fintype V]

/-- Uniform strong convergence on each fixed compact time interval.
This is an exact state-norm assertion for all original states. -/
def CompactTimeStrong (u : ℕ→ℝ→H→H) (v : ℝ→H→H) : Prop :=
  ∀ (x : H) (tmax ε : ℝ), 0≤tmax → 0<ε →
    ∃ J : ℕ, ∀ j≥J, ∀ t : ℝ, |t|≤tmax → ‖u j t x-v t x‖<ε

/-- Literal bounded Hamiltonian exponential on the Hilbert space. -/
def boundedEvolution (A : H →L[ℂ] H) (t : ℝ) (x : H) : H :=
  (NormedSpace.exp ((-Complex.I*(t:ℂ)) • A)) x

/-- Additional standard bounded spectral-calculus properties of the
literal r_ℓ function on nonnegative operators. -/
structure SpectralRegulatorTheory (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] extends SpectralFormContinuation H where
  positive_bounded : ∀ (A : H→L[ℂ] H), BoundedSymPos A → ∀ n : ℕ,
    BoundedSymPos (boundedFC A (reg (n+1)))
  norm_bounded : ∀ (A : H→L[ℂ] H), BoundedSymPos A → ∀ n : ℕ,
    ‖boundedFC A (reg (n+1))‖ ≤ n+1

/-- Two usual general compact-time convergence theorems. For bounded
operators the hypothesis is uniform boundedness and strong operator
convergence, not strong resolvent of an arbitrary truncation. For
unbounded positive self-adjoint A the graph equation at -1 is the
standard strong resolvent criterion. The target group has the exact
Stone derivative generator from the earlier repaired theorem. -/
structure UnitaryContinuity (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  bounded_strong : ∀ (A : ℕ→H→L[ℂ] H) (B : H→L[ℂ] H),
    (∀ n,BoundedSymPos (A n)) → BoundedSymPos B →
    (∃ M : ℝ,∀ n, ‖A n‖≤M) →
    (∀ x : H,Tendsto (fun n => A n x) atTop (𝓝 (B x))) →
    CompactTimeStrong (fun n => boundedEvolution (A n)) (boundedEvolution B)
  resolvent_strong : ∀ (A : ℕ→H→L[ℂ] H) (B : H→ₗ.[ℂ] H)
    (U : PhysicalStoneGroup B),
    (∀ n,BoundedSymPos (A n)) → IsSelfAdjoint B → Positive B →
    (∀ x : H,∃ u : ℕ→H,∃ z : H,
      (∀ n,u n+A n (u n)=x) ∧ (z,x-z)∈B.graph ∧ Tendsto u atTop (𝓝 z)) →
    CompactTimeStrong (fun n => boundedEvolution (A n)) (fun t x => U.U t x)

def finiteHamiltonian (S : SpectralRegulatorTheory H) (b : HilbertBasis I ℂ H)
    (cap : I→ℕ) (hc : ∀ J,{i | cap i≤J}.Finite) (W : V→Word b) (ℓ J : ℕ) :
      H→L[ℂ] H :=
  ∑ v,S.boundedFC (finiteGram b cap hc (W v) J) (reg (ℓ+1))

def boundedHamiltonian (S : SpectralRegulatorTheory H) (b : HilbertBasis I ℂ H)
    (W : V→Word b) (ℓ : ℕ) : H→L[ℂ] H :=
  ∑ v,S.unboundedFC (gram (T0 b (W v)).closure) (reg (ℓ+1))

theorem inner_unitary_limit (S : SpectralRegulatorTheory H) (U : UnitaryContinuity H)
    (b : HilbertBasis I ℂ H) (cap : I→ℕ) (hc : ∀ J,{i | cap i≤J}.Finite)
    (W : V→Word b) (ℓ : ℕ) :
    CompactTimeStrong (fun J => boundedEvolution (finiteHamiltonian S b cap hc W ℓ J))
      (boundedEvolution (boundedHamiltonian S b W ℓ)) := by
  have hA (v : V) : IsSelfAdjoint (gram (T0 b (W v)).closure) ∧
      Positive (gram (T0 b (W v)).closure) := by
    have hd := (spinCore_dense b).mono (T0 b (W v)).le_closure.1
    exact ⟨gram_selfAdjoint _ hd (T0_closable b (W v)).closure_isClosed,gram_nonnegative _ hd⟩
  apply U.bounded_strong
  · intro J
    exact bounded_sum_positive _ (fun v => S.positive_bounded _
      (finiteGram_sym_pos b cap hc (W v) J) ℓ)
  · exact bounded_sum_positive _ (fun v => S.regular_positive _ (hA v).1 (hA v).2 ℓ)
  · refine ⟨(Fintype.card V : ℝ)*(ℓ+1),fun J => ?_⟩
    unfold finiteHamiltonian
    calc
      _ ≤ ∑ v, ‖S.boundedFC (finiteGram b cap hc (W v) J) (reg (ℓ+1))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _v : V,(ℓ+1 : ℝ) :=
        Finset.sum_le_sum (fun v _ => S.norm_bounded _ (finiteGram_sym_pos b cap hc (W v) J) ℓ)
      _ = _ := by simp [nsmul_eq_mul,mul_add]
  · intro x
    have h := physical_regulator_inner_limit S.toSpectralFormContinuation.toSpectralContinuity
      b cap hc W (ℓ+1) (by positivity) x
    simpa [finiteHamiltonian,boundedHamiltonian,sum_apply] using h

/-- Actual native finite-spin/Yosida ordered double limit: local
bounded regulator sequence removed in the source order. Existence
of a genuine unitary group and its positive actual generator are the
previous checked original native Hamiltonian construction. -/
theorem native_ordered_unitary (roots : SpectralOcticRoot H) (stone : StoneTheorem H)
    (S : SpectralRegulatorTheory H) (mono : MonotoneStackFormTheorem H V) (U : UnitaryContinuity H)
    (b : HilbertBasis I ℂ H) (cap : I→ℕ) (hc : ∀ J,{i | cap i≤J}.Finite) (W : V→Word b) :
    ∃ R : V→H→ₗ.[ℂ] H, ∃ P : PhysicalStoneGroup (gram (stack R)),
      (∀ v, IsSelfAdjoint (R v) ∧ Positive (R v) ∧ ∀ x y,
        powerGraph (R v) 8 x y ↔ (x,y)∈(gram (T0 b (W v)).closure).graph) ∧
      (∀ ℓ, CompactTimeStrong (fun J => boundedEvolution (finiteHamiltonian S b cap hc W ℓ J))
        (boundedEvolution (boundedHamiltonian S b W ℓ))) ∧
      CompactTimeStrong (fun ℓ => boundedEvolution (boundedHamiltonian S b W ℓ))
        (fun t x => P.U t x) := by
  have h : NativeWordCore (spinCore b) (fun v => T0 b (W v)) (fun v => T0 b (adj (W v))) :=
    word_core W
  obtain ⟨R,hR,hSA,hRes⟩ := native_outer_resolvent roots S.toSpectralFormContinuation mono
    (spinCore b) _ _ h
  obtain ⟨P⟩ := stone _ hSA
  refine ⟨R,P,hR,fun ℓ => inner_unitary_limit S U b cap hc W ℓ,?_⟩
  apply U.resolvent_strong _ _ P
  · intro n
    apply bounded_sum_positive
    intro v
    have hd := (spinCore_dense b).mono (T0 b (W v)).le_closure.1
    exact S.regular_positive _
      (gram_selfAdjoint _ hd (T0_closable b (W v)).closure_isClosed) (gram_nonnegative _ hd) n
  · exact hSA
  · have hd : Dense ((stack R).domain : Set H) := by
      apply dense_commonDomain R (spinCore b) (spinCore_dense b)
      intro v x hx
      have hg := core_in_localGram (spinCore b) _ _ h v hx
      obtain ⟨y,hy⟩ := LinearPMap.mem_domain_iff.mp hg
      obtain ⟨z,hz,_⟩ := (hR v).2.2 x y |>.2 hy
      exact LinearPMap.mem_domain_of_mem_graph hz
    exact gram_nonnegative _ hd
  · exact hRes

#print axioms inner_unitary_limit
#print axioms native_ordered_unitary
end
end LQG.Canonical.HLLOrderedUnitaryLimit
