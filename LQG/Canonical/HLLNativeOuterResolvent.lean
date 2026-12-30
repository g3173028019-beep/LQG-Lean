import LQG.Canonical.HLLOrderedFormLimit

/-! Apply the standard monotone closed-form theorem to the specified
original minimal signed primitive and its actual Hilbert root sum.
This is the ordered outer ℓ→∞ resolvent limit in the original note,
not an assertion that common finite spin tests are a form core for
all local fractional operators simultaneously. -/
namespace LQG.Canonical.HLLNativeOuterResolvent
open Filter Set
open scoped InnerProductSpace Topology LinearPMap
open LQG.Canonical.ReducedDustHilbertOperators LQG.Canonical.ReducedDustGramOperator
open LQG.Canonical.ReducedDustActualPositiveHamiltonian
open LQG.Canonical.HLLOrderedFormLimit LQG.Canonical.HLLRectangularSpectralRegulators
noncomputable section
set_option maxHeartbeats 80000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {V : Type*} [Fintype V]

theorem bounded_sum_positive (A : V → H →L[ℂ] H) (hA : ∀ v,BoundedSymPos (A v)) :
    BoundedSymPos (∑ v,A v) := by
  constructor
  · intro x y
    simp only [sum_apply,sum_inner,inner_sum]
    exact Finset.sum_congr rfl (fun v _ => (hA v).1 x y)
  · intro x
    simp only [sum_apply,inner_sum,Complex.re_sum]
    exact Finset.sum_nonneg (fun v _ => (hA v).2 x)

/-- Specialization of the standard monotone closed-form theorem to an
arbitrary finite Hilbert target stack; no constraint or geometry data. -/
def MonotoneStackFormTheorem (H V : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Fintype V] : Prop :=
  ∀ (R : H →ₗ.[ℂ] PiLp 2 (fun _ : V => H)) (A : ℕ → H →L[ℂ] H),
    R.IsClosed → Dense (R.domain : Set H) →
    (∀ n,BoundedSymPos (A n)) →
    (∀ x,Monotone (fun n => boundedForm (A n) x)) →
    (∀ x,(⨆ n, boundedForm (A n) x)=form R x) →
    ∀ x : H, ∃ u : ℕ→H, ∃ z : H,
       (∀ n,u n + A n (u n)=x) ∧ (z,x-z)∈(gram R).graph ∧ Tendsto u atTop (𝓝 z)

theorem outer_resolvent_given (S : SpectralFormContinuation H) (mono : MonotoneStackFormTheorem H V)
    (A R : V → H →ₗ.[ℂ] H)
    (hA : ∀ v, IsSelfAdjoint (A v) ∧ Positive (A v))
    (hR : ∀ v, IsSelfAdjoint (R v) ∧ Positive (R v) ∧
      ∀ x y, powerGraph (R v) 8 x y ↔ (x,y)∈(A v).graph)
    (hc : (stack R).IsClosed) (hd : Dense ((stack R).domain : Set H)) :
      ∀ x : H, ∃ u : ℕ→H, ∃ z : H,
        (∀ n,u n + (∑ v,S.unboundedFC (A v) (reg (n+1))) (u n)=x) ∧
        (z,x-z)∈(gram (stack R)).graph ∧ Tendsto u atTop (𝓝 z) := by
  let B := fun n : ℕ => ∑ v,S.unboundedFC (A v) (reg (n+1))
  have hB (n : ℕ) : BoundedSymPos (B n) :=
    bounded_sum_positive _ (fun v => S.regular_positive (A v) (hA v).1 (hA v).2 n)
  have hm (x : H) : Monotone (fun n => boundedForm (B n) x) := by
    intro n m hnm
    change boundedForm (∑ v,S.unboundedFC (A v) (reg (n+1))) x ≤
      boundedForm (∑ v,S.unboundedFC (A v) (reg (m+1))) x
    rw [bounded_sum_form _ (fun v => S.regular_positive (A v) (hA v).1 (hA v).2 n),
      bounded_sum_form _ (fun v => S.regular_positive (A v) (hA v).1 (hA v).2 m)]
    exact Finset.sum_le_sum (fun v _ => S.regular_mono (A v) (hA v).1 (hA v).2 x hnm)
  have he (x : H) : (⨆ n,boundedForm (B n) x)=form (stack R) x :=
    full_outer_form_limit S A R hA hR x
  exact mono (stack R) B hc hd hB hm he

/-- The prior note's actual outer limit for every Hilbert state, with
the exact physically chosen local spectral regulator. The universal
spectral root and monotone convergence theorem are the named
standard operator-theory inputs, not assumed HLL conclusions. -/
theorem native_outer_resolvent (roots : SpectralOcticRoot H)
    (S : SpectralFormContinuation H) (mono : MonotoneStackFormTheorem H V)
    (D : Submodule ℂ H) (T F : V → H →ₗ.[ℂ] H) (h : NativeWordCore D T F) :
    ∃ R : V→H→ₗ.[ℂ] H,
      (∀ v, IsSelfAdjoint (R v) ∧ Positive (R v) ∧ ∀ x y,
        powerGraph (R v) 8 x y ↔ (x,y)∈(gram (T v).closure).graph) ∧
      IsSelfAdjoint (gram (stack R)) ∧
      ∀ x : H, ∃ u : ℕ→H, ∃ z : H,
        (∀ n,u n + (∑ v,S.unboundedFC (gram (T v).closure) (reg (n+1))) (u n)=x) ∧
        (z,x-z)∈(gram (stack R)).graph ∧ Tendsto u atTop (𝓝 z) := by
  obtain ⟨R,hR,hD,hc,hd,hSA,hpos⟩ := original_positive_Hamiltonian roots D T F h
  let A := fun v => gram (T v).closure
  have hA (v : V) : IsSelfAdjoint (A v) ∧ Positive (A v) := by
    have hdT : Dense ((T v).domain : Set H) := by rw [h.sourceDomain v]; exact h.dense
    have hdF : Dense ((F v).domain : Set H) := by rw [h.formalDomain v]; exact h.dense
    obtain ⟨hc,_,hd⟩ := minimal_closed_primitive (T v) (F v) hdT hdF (h.pairing v)
    exact ⟨gram_selfAdjoint _ hd hc,gram_nonnegative _ hd⟩
  exact ⟨R,hR,hSA,outer_resolvent_given S mono A R hA hR hc hd⟩

#print axioms native_outer_resolvent
end
end LQG.Canonical.HLLNativeOuterResolvent
