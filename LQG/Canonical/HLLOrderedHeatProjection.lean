import LQG.Canonical.HLLOrderedUnitaryLimit
import LQG.Canonical.HLLActualPhysicalZeroSector

/-! Actual kernel projection in the prior HLL approximation note:
τ→∞ after the correctly ordered inner J→∞, outer ℓ→∞ limits.
The exact kernel is the intersection of the original closed signed
primitive domains, not the zero eigenspace of finite matrices. -/
namespace LQG.Canonical.HLLOrderedHeatProjection
open Filter Set
open scoped Topology InnerProductSpace LinearPMap
open LQG.Canonical.ReducedDustSpinCore LQG.Canonical.HLLNativeFiniteWords
open LQG.Canonical.ReducedDustActualPositiveHamiltonian
open LQG.Canonical.ReducedDustGramOperator LQG.Canonical.ReducedDustHilbertOperators
open LQG.Canonical.HLLClosedGraphCutLimit LQG.Canonical.HLLRectangularResolvent
open LQG.Canonical.HLLRectangularSpectralRegulators LQG.Canonical.HLLOrderedFormLimit
open LQG.Canonical.HLLNativeOuterResolvent LQG.Canonical.HLLOrderedUnitaryLimit
open LQG.Canonical.HLLActualPhysicalZeroSector
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {I V : Type*} [Fintype V]

def zeroSpace (A : H →ₗ.[ℂ] H) : Submodule ℂ H :=
  A.graph.comap ((LinearMap.id : H →ₗ[ℂ] H).prod (0 : H →ₗ[ℂ] H))

theorem zeroSpace_mem (A : H →ₗ.[ℂ] H) (x : H) :
    x∈zeroSpace A ↔ (x,0)∈A.graph := Iff.rfl

theorem zeroSpace_closed (A : H →ₗ.[ℂ] H) (hA : A.IsClosed) :
    IsClosed (zeroSpace A : Set H) := by
  change IsClosed ((fun x : H => (x,(0:H))) ⁻¹' (A.graph : Set (H×H)))
  exact hA.preimage (continuous_id.prodMk continuous_const)

def zeroProjection (A : H →ₗ.[ℂ] H) (hA : A.IsClosed) : H→L[ℂ] H :=
  letI : CompleteSpace (zeroSpace A) := (zeroSpace_closed A hA).completeSpace_coe
  (zeroSpace A).starProjection

/-- The bounded Hilbert heat evolution is the literal operator
exponential, not a square-root reordering. -/
def boundedHeat (A : H→L[ℂ] H) (τ : ℝ) : H→L[ℂ] H :=
  NormedSpace.exp (-(τ:ℂ) • A)

/-- Standard general self-adjoint spectral heat theorems. For fixed
positive time exp(-τ s) is bounded continuous on s≥0; strong
resolvent convergence and heat-to-kernel projection are spectral
theorem consequences. No model-specific conclusions are assumed. -/
structure HeatContinuity (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  unboundedHeat : (H→ₗ.[ℂ] H) → ℝ → H→L[ℂ] H
  bounded_strong : ∀ (A : ℕ→H→L[ℂ] H) (B : H→L[ℂ] H),
    (∀ n,BoundedSymPos (A n)) → BoundedSymPos B → (∃ M : ℝ,∀ n,‖A n‖≤M) →
    (∀ x : H,Tendsto (fun n=>A n x) atTop (𝓝 (B x))) →
    ∀ τ≥0, ∀ x : H,Tendsto (fun n=>boundedHeat (A n) τ x) atTop (𝓝 (boundedHeat B τ x))
  resolvent_strong : ∀ (A : ℕ→H→L[ℂ] H) (B : H→ₗ.[ℂ] H),
    (∀ n,BoundedSymPos (A n)) → IsSelfAdjoint B → Positive B →
    (∀ x : H,∃ u : ℕ→H,∃ z : H,
      (∀ n,u n + A n (u n)=x) ∧ (z,x-z)∈B.graph ∧ Tendsto u atTop (𝓝 z)) →
    ∀ τ≥0,∀ x : H,Tendsto (fun n=>boundedHeat (A n) τ x) atTop (𝓝 (unboundedHeat B τ x))
  kernel_limit : ∀ (B : H→ₗ.[ℂ] H) (hB : IsSelfAdjoint B), Positive B →
    ∀ x : H,Tendsto (fun τ : ℝ=>unboundedHeat B τ x) atTop
      (𝓝 (zeroProjection B hB.isClosed x))

theorem inner_heat_limit (S : SpectralRegulatorTheory H) (U : HeatContinuity H)
    (b : HilbertBasis I ℂ H) (cap : I→ℕ) (hc : ∀ J,{i | cap i≤J}.Finite)
    (W : V→Word b) (ℓ : ℕ) (τ : ℝ) (hτ : 0≤τ) (x : H) :
    Tendsto (fun J : ℕ => boundedHeat (finiteHamiltonian S b cap hc W ℓ J) τ x) atTop
      (𝓝 (boundedHeat (boundedHamiltonian S b W ℓ) τ x)) := by
  have hA (v : V) : IsSelfAdjoint (gram (T0 b (W v)).closure) ∧
      Positive (gram (T0 b (W v)).closure) := by
    have hd := (spinCore_dense b).mono (T0 b (W v)).le_closure.1
    exact ⟨gram_selfAdjoint _ hd (T0_closable b (W v)).closure_isClosed,gram_nonnegative _ hd⟩
  apply U.bounded_strong _ _ _ _ _ _ τ hτ x
  · intro J
    exact bounded_sum_positive _ (fun v => S.positive_bounded _
      (finiteGram_sym_pos b cap hc (W v) J) ℓ)
  · exact bounded_sum_positive _ (fun v => S.regular_positive _ (hA v).1 (hA v).2 ℓ)
  · refine ⟨(Fintype.card V : ℝ)*(ℓ+1),fun J => ?_⟩
    unfold finiteHamiltonian
    calc
      _ ≤ ∑ v, ‖S.boundedFC (finiteGram b cap hc (W v) J) (reg (ℓ+1))‖ := norm_sum_le _ _
      _ ≤ ∑ _v : V,(ℓ+1 : ℝ) :=
        Finset.sum_le_sum (fun v _ => S.norm_bounded _ (finiteGram_sym_pos b cap hc (W v) J) ℓ)
      _ = _ := by simp [nsmul_eq_mul,mul_add]
  · intro y
    have h := physical_regulator_inner_limit S.toSpectralFormContinuation.toSpectralContinuity
      b cap hc W (ℓ+1) (by positivity) y
    simpa [finiteHamiltonian,boundedHamiltonian,sum_apply] using h

theorem native_ordered_heat_projection (roots : SpectralOcticRoot H)
    (S : SpectralRegulatorTheory H) (mono : MonotoneStackFormTheorem H V)
    (U : HeatContinuity H) (b : HilbertBasis I ℂ H) (cap : I→ℕ)
    (hc : ∀ J,{i | cap i≤J}.Finite) (W : V→Word b) :
    ∃ R : V→H→ₗ.[ℂ] H, ∃ hSA : IsSelfAdjoint (gram (stack R)),
      (∀ x : H,x∈zeroSpace (gram (stack R)) ↔ ∀ v,(x,0)∈(T0 b (W v)).closure.graph) ∧
      (∀ ℓ τ,0≤τ → ∀ x : H,
        Tendsto (fun J : ℕ=>boundedHeat (finiteHamiltonian S b cap hc W ℓ J) τ x) atTop
          (𝓝 (boundedHeat (boundedHamiltonian S b W ℓ) τ x))) ∧
      (∀ τ,0≤τ → ∀ x : H,
        Tendsto (fun ℓ : ℕ=>boundedHeat (boundedHamiltonian S b W ℓ) τ x) atTop
          (𝓝 (U.unboundedHeat (gram (stack R)) τ x))) ∧
      ∀ x : H,Tendsto (fun τ : ℝ=>U.unboundedHeat (gram (stack R)) τ x) atTop
        (𝓝 (zeroProjection (gram (stack R)) hSA.isClosed x)) := by
  have h : NativeWordCore (spinCore b) (fun v => T0 b (W v)) (fun v => T0 b (adj (W v))) := word_core W
  obtain ⟨R,hR,hSA,hRes⟩ := native_outer_resolvent roots S.toSpectralFormContinuation mono
    (spinCore b) _ _ h
  have hD : spinCore b ≤ (stack R).domain := by
    intro x hx
    apply (mem_commonDomain R x).2
    intro v
    have hg := core_in_localGram (spinCore b) _ _ h v hx
    obtain ⟨y,hy⟩ := LinearPMap.mem_domain_iff.mp hg
    obtain ⟨z,hz,_⟩ := (hR v).2.2 x y |>.2 hy
    exact LinearPMap.mem_domain_of_mem_graph hz
  have hd : Dense ((stack R).domain : Set H) := (spinCore_dense b).mono hD
  have hpos := gram_nonnegative (stack R) hd
  refine ⟨R,hSA,?_,fun ℓ τ hτ x => inner_heat_limit S U b cap hc W ℓ τ hτ x,?_,
    U.kernel_limit _ hSA hpos⟩
  · exact fun x => (zeroSpace_mem _ _).trans (joint_zero_actual (spinCore b) _ _ R h hR hD hd x)
  · apply U.resolvent_strong _ _ _ hSA hpos hRes
    intro n
    apply bounded_sum_positive
    intro v
    have hd := (spinCore_dense b).mono (T0 b (W v)).le_closure.1
    exact S.regular_positive _
      (gram_selfAdjoint _ hd (T0_closable b (W v)).closure_isClosed) (gram_nonnegative _ hd) n

#print axioms native_ordered_heat_projection
end
end LQG.Canonical.HLLOrderedHeatProjection
