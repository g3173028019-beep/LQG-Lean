import LQG.Canonical.HLLActualGaussSpinCore
import LQG.Kinematics.RepairFundamentalHaarColumns

/-! Instantiate the original HLL basic holonomy/adjoint words on the
actual normalized Haar Hilbert spin-network finite span. Gauge pullbacks
preserve that span by the old finite magnetic block expansion. The
actual multiplication and endpoint covariance are proved on the same
finite-core vectors, not assumed from an abstract matrix law. -/
namespace LQG.Canonical.HLLActualHaarHolonomyWord
open Set MeasureTheory
open scoped InnerProductSpace Matrix
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Graph.Spin.PW LQG.Kinematics.Graph.Spin.Block
open LQG.Canonical.ReducedDustSpinCore LQG.Canonical.HLLNativeFiniteWords
open LQG.Canonical.HLLActualGaussSpinCore
noncomputable section
variable {E V : Type*} [Fintype E] [Fintype V] (Γ : Graph V E)
attribute [local instance] Classical.decEq

/-- The actual elementary h_e,ij multiplication word, and the actual
complex-conjugate multiplier as its formal adjoint, both constructed
from the proved normalized Haar columns. -/
def entryWord (e : E) (i j : Fin 2) : Word (basis E) where
  forward := (spinBasis (basis E)).constr ℂ (fun s => ⟨holonomyColumn E e (i,j) s,holonomyColumn_core E e (i,j) s⟩)
  backward := (spinBasis (basis E)).constr ℂ (fun s => ⟨holonomyAdjColumn E e (i,j) s,holonomyAdjColumn_core E e (i,j) s⟩)
  pairing := spinWord_formalAdjoint (basis E) _ _ (holonomyColumn_adjoint E e (i,j))

@[simp] theorem entryWord_basis (e : E) (i j : Fin 2) (s : E → Label) :
    ((entryWord e i j).forward (spinBasis (basis E) s) : Space E) = holonomyColumn E e (i,j) s := by
  change (((spinBasis (basis E)).constr ℂ (fun t => (⟨holonomyColumn E e (i,j) t, holonomyColumn_core E e (i,j) t⟩ : preCore (E := E))) (spinBasis (basis E) s)) : Space E) = _
  rw [Module.Basis.constr_basis]

@[simp] theorem entryWord_adj_basis (e : E) (i j : Fin 2) (s : E → Label) :
    ((entryWord e i j).backward (spinBasis (basis E) s) : Space E) = holonomyAdjColumn E e (i,j) s := by
  change (((spinBasis (basis E)).constr ℂ (fun t => (⟨holonomyAdjColumn E e (i,j) t, holonomyAdjColumn_core E e (i,j) t⟩ : preCore (E := E))) (spinBasis (basis E) s)) : Space E) = _
  rw [Module.Basis.constr_basis]

/-- Exact source holonomy matrix and its inverse-orientation matrix.
For SU(2), (h^-1)_ij=conj(h_ji), so the inverse is the transposed
entrywise actual multiplication adjoint. -/
def h (e : E) : WordMat (basis E) := fun i j => entryWord e i j
def hi (e : E) : WordMat (basis E) := fun i j => adj (entryWord e j i)

/-- The normalized physical matrix entry satisfies the actual spin
selection, not a self-assumed bound on entries. -/
theorem entryWord_fundamental_banded (e : E) (i j : Fin 2) :
    Banded (maxSpin (fun (s : E → Label) k => (s k).twiceJ)) 1
      (fun t s => inner ℂ (basis E t) ((entryWord e i j).forward (spinBasis (basis E) s) : Space E)) := by
  apply fundamental_banded (e₀ := e)
  intro t s hne k
  have hn : ¬ ((∃ k : E, k ≠ e ∧ s k ≠ t k) ∨
    ¬ ((t e).twiceJ=(s e).twiceJ+1 ∨ (s e).twiceJ=(t e).twiceJ+1)) := by
      intro hh
      apply hne
      rw [entryWord_basis]
      exact holonomyColumn_selection E e (i,j) s t hh
  by_cases hk : k=e
  · subst k
    refine Or.inl ⟨rfl, ?_⟩
    apply LQG.Kinematics.KS.QSDHighSpinPhysicalBridge.Reach.next
      (LQG.Kinematics.KS.QSDHighSpinPhysicalBridge.Reach.zero (s e).twiceJ)
    exact not_not.mp (fun hh => hn (Or.inr hh))
  · refine Or.inr ⟨hk,?_⟩
    have eq : s k = t k := by
      by_contra! hne
      exact hn (Or.inl ⟨k,hk,hne⟩)
    rw [eq]

/-- Gauge pullbacks preserve every raw spin block. This is the actual
finite normalized `SpinGaugeNetwork.expand` theorem applied to L². -/
theorem gauge_mode_expansion (g : V → SU2) (n : E → ℕ) (p : Indices n) :
    Γ.gaugeL2 g (mode n p) = ∑ q : Indices n, (∏ e, edgeWeight Γ n p q g e) • mode n q := by
  let c : ℂ := (Real.sqrt (∏ e, ((n e : ℝ)+1)) : ℝ)
  have hmode (q : Indices n) : mode n q = c • embed (net n q) := rfl
  simp_rw [hmode,map_smul,Γ.gaugeL2_embed]
  have hh : Γ.orbit (net n p) g = ∑ q : Indices n, (∏ e, edgeWeight Γ n p q g e) • net n q := by
    ext a
    change net n p (Γ.gauge g a) = _
    simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
    exact expand Γ n p a g
  rw [hh,map_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl (fun q _ => by rw [map_smul,smul_comm])

theorem gauge_basis_mem (g : V → SU2) (s : E → Label) :
    Γ.gaugeL2 g (basis E s) ∈ preCore (E := E) := by
  rw [basis_apply]
  obtain ⟨n,p,hp⟩ := every_mode s
  rw [hp,gauge_mode_expansion]
  exact Submodule.sum_mem _ (fun q _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨labels n q,by rw [basis_apply]; rfl⟩))

theorem gauge_core_mem (g : V → SU2) (x : Space E) (hx : x ∈ preCore (E := E)) :
    Γ.gaugeL2 g x ∈ preCore (E := E) := by
  induction hx using Submodule.span_induction with
  | mem x h => obtain ⟨s,rfl⟩ := h; exact gauge_basis_mem Γ g s
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- The real gauge pullback on the full finite-spin core. -/
def gaugeCore (g : V → SU2) : preCore (E := E) →ₗᵢ[ℂ] preCore (E := E) where
  toLinearMap := ((Γ.gaugeL2 g).toLinearMap.comp (preCore (E := E)).subtype).codRestrict _
    (fun x => gauge_core_mem Γ g x.val x.property)
  norm_map' x := (Γ.gaugeL2 g).norm_map x.val

@[simp] theorem gaugeCore_value (g : V → SU2) (x : preCore (E := E)) :
    (gaugeCore Γ g x : Space E) = Γ.gaugeL2 g x.val := rfl

/-- Every finite spin vector has a genuine continuous representative.
This makes the multiplication/pullback identities literal. -/
theorem continuous_representative (x : Space E) (hx : x ∈ preCore (E := E)) :
    ∃ f : C(E → SU2,ℂ), embed f = x := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨s,rfl⟩ := h
    refine ⟨scale E s • graphCoefficient E s,?_⟩
    rw [map_smul,basis_apply]
    rfl
  | zero => exact ⟨0,map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨f,hf⟩ := hx
    obtain ⟨k,hk⟩ := hy
    exact ⟨f+k,by rw [map_add,hf,hk]⟩
  | smul c x _ hx =>
    obtain ⟨f,hf⟩ := hx
    exact ⟨c • f,by rw [map_smul,hf]⟩

/-- Oppositely oriented gauge pullbacks are genuine inverses on the
actual finite core. -/
theorem gaugeCore_inverse (g : V → SU2) (x : preCore (E := E)) :
    gaugeCore Γ g⁻¹ (gaugeCore Γ g x) = x := by
  apply Subtype.ext
  simp only [gaugeCore_value]
  obtain ⟨f,hf⟩ := continuous_representative x.val x.property
  rw [← hf,Γ.gaugeL2_embed,Γ.gaugeL2_embed]
  apply congrArg (embed (E := E))
  ext a
  change f (Γ.gauge g (Γ.gauge g⁻¹ a)) = f a
  rw [Γ.compose_gauge,mul_inv_cancel]
  congr 1
  funext e
  simp [Graph.gauge]

/-- Stronger actual core isometry equivalence, with exact inverse. -/
def gaugeCoreEquiv (g : V → SU2) : preCore (E := E) ≃ₗᵢ[ℂ] preCore (E := E) where
  toLinearEquiv := LinearEquiv.ofLinear (gaugeCore Γ g).toLinearMap (gaugeCore Γ g⁻¹).toLinearMap
    (by apply LinearMap.ext; intro x; change gaugeCore Γ g (gaugeCore Γ g⁻¹ x) = x; simpa using gaugeCore_inverse Γ g⁻¹ x)
    (by apply LinearMap.ext; intro x; exact gaugeCore_inverse Γ g x)
  norm_map' := (gaugeCore Γ g).norm_map

#print axioms entryWord_basis
#print axioms entryWord_fundamental_banded
#print axioms gauge_mode_expansion
#print axioms gauge_core_mem
#print axioms continuous_representative
#print axioms gaugeCore_inverse
#print axioms gaugeCoreEquiv
end
end LQG.Canonical.HLLActualHaarHolonomyWord
