import LQG.Canonical.HLLNativeFiniteWords
import LQG.Kinematics.InvariantSpinBasis

/-! Actual normalized finite-graph SU(2) Peter–Weyl/Gauss spaces and
finite-spin cores used in the HLL Hamiltonian (2005.00883v3 §2.2).
Reuse the existing true Haar and invariant spin network Hilbert bases.
The Gauss inclusion/projection on the finite-spin spans and its
adjoint and left inverse are constructed here, not taken as hypotheses. -/
namespace LQG.Canonical.HLLActualGaussSpinCore
open Set MeasureTheory
open scoped InnerProductSpace
open LQG.Canonical.ReducedDustSpinCore
open LQG.Canonical.HLLNativeFiniteWords
open LQG.Kinematics
open LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Graph
open LQG.Kinematics.Graph.Spin.PW
open LQG.Kinematics.Graph.Spin.Block
noncomputable section
variable {E V : Type*} [Fintype E] [Fintype V] (Γ : Graph V E)

abbrev preCore := spinCore (basis E)
abbrev invariantCore := spinCore (gaussBasis Γ)

/-- The existing actual projected mode expansion is finite in its
original spin block, hence lies in the full normalized PW finite span. -/
theorem projected_mem_preCore (n : E → ℕ) (p : Indices n) :
    (projected Γ n p : Space E) ∈ preCore (E := E) := by
  rw [projected_expansion]
  apply Submodule.sum_mem
  intro q _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨labels n q, by rw [basis_apply]; rfl⟩

/-- Every vector of a genuine invariant spin sector lies in the same
finite PW span before Gauss projection. -/
theorem sector_mem_preCore (n : E → ℕ) (x : Γ.gaussSpace) (hx : x ∈ sector Γ n) :
    (x : Space E) ∈ preCore (E := E) := by
  induction hx using Submodule.span_induction with
  | mem x h => obtain ⟨p,rfl⟩ := h; exact projected_mem_preCore Γ n p
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul c x _ hx => exact Submodule.smul_mem _ c hx

/-- Actual normalized Gauss spin-network basis inclusion. -/
theorem network_mem_preCore (s : Index Γ) :
    (gaussBasis Γ s : Space E) ∈ preCore (E := E) := by
  rw [gaussBasis_apply]
  exact sector_mem_preCore Γ s.1 _ (frame Γ s.1 s.2).property

theorem invariantCore_inclusion (x : Γ.gaussSpace) (hx : x ∈ invariantCore Γ) :
    (x : Space E) ∈ preCore (E := E) := by
  induction hx using Submodule.span_induction with
  | mem x h => obtain ⟨s,rfl⟩ := h; exact network_mem_preCore Γ s
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul c x _ hx => exact Submodule.smul_mem _ c hx

/-- The finite linear combination of the actual orthonormal intertwiner
frame spans its entire invariant spin sector. -/
theorem sector_mem_invariantCore (n : E → ℕ) (x : sector Γ n) :
    x.val ∈ invariantCore Γ := by
  have hs : (∑ i, (frame Γ n).repr x i • (frame Γ n i).val) = x.val := by
    simpa using congrArg Subtype.val ((frame Γ n).sum_repr x)
  rw [← hs]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨⟨n,i⟩,by rw [gaussBasis_apply]; rfl⟩))

theorem projection_basis_mem (s : E → Label) :
    Γ.gaussSpace.orthogonalProjectionOnto (basis E s) ∈ invariantCore Γ := by
  rw [basis_apply]
  obtain ⟨n,p,hp⟩ := every_mode s
  rw [hp]
  exact sector_mem_invariantCore Γ n ⟨projected Γ n p, Submodule.subset_span ⟨p,rfl⟩⟩

theorem projection_mem_invariantCore (x : Space E) (hx : x ∈ preCore (E := E)) :
    Γ.gaussSpace.orthogonalProjectionOnto x ∈ invariantCore Γ := by
  induction hx using Submodule.span_induction with
  | mem x h => obtain ⟨s,rfl⟩ := h; exact projection_basis_mem Γ s
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- True Gauss inclusion on the finite spin-network core. -/
def J : invariantCore Γ →ₗ[ℂ] preCore (E := E) :=
  (Γ.gaussSpace.subtype.comp (invariantCore Γ).subtype).codRestrict _
    (fun x => invariantCore_inclusion Γ x.val x.property)

/-- True Haar Gauss orthogonal projection restricted to the finite
PW span, with the codomain the actual normalized Gauss finite span. -/
def P : preCore (E := E) →ₗ[ℂ] invariantCore Γ :=
  (Γ.gaussSpace.orthogonalProjectionOnto.toLinearMap.comp
    (preCore (E := E)).subtype).codRestrict _ (fun x => projection_mem_invariantCore Γ x.val x.property)

@[simp] theorem J_value (x : invariantCore Γ) :
    (J Γ x : Space E) = (x.val : Space E) := rfl
@[simp] theorem P_value (x : preCore (E := E)) :
    (P Γ x : Γ.gaussSpace) = Γ.gaussSpace.orthogonalProjectionOnto x.val := rfl

/-- Actual Gauss inclusion/projection pairing; this eliminates the
abstract `hp` placeholder in the original native core bridge. -/
theorem J_P_adjoint (x : invariantCore Γ) (y : preCore (E := E)) :
    inner ℂ (J Γ x : Space E) y.val = inner ℂ x.val (P Γ y : Γ.gaussSpace) := by
  change inner ℂ (x.val : Space E) y.val = inner ℂ x.val (Γ.gaussSpace.orthogonalProjectionOnto y.val)
  exact (Γ.gaussSpace.inner_orthogonalProjectionOnto_eq_of_mem_left x.val y.val).symm

/-- The actual projector is the left inverse on the invariant finite
span. Completeness of the full Gauss Hilbert subspace is inherited
from its previously established closedness. -/
theorem P_J (x : invariantCore Γ) : P Γ (J Γ x) = x := by
  apply Subtype.ext
  change Γ.gaussSpace.orthogonalProjectionOnto (x.val : Space E) = x.val
  exact Γ.gaussSpace.orthogonalProjectionOnto_mem_subspace_eq_self x.val

/-- The finite-spin Gauss compression is an exact instance of the
checked whole-graph native word interface, with actual J/P data. -/
def actualGaussWord (W : Word (basis E)) : Word (gaussBasis Γ) :=
  gaussWord (gaussBasis Γ) (J Γ) (P Γ) (J_P_adjoint Γ) W

/-- Original gauge-invariant word restriction on each actual finite
state whenever it commutes with the actual finite Gauss projector. -/
theorem actualGauss_restriction (W : Word (basis E))
    (h : ∀ x : preCore (E := E), J Γ (P Γ (W.forward x)) = W.forward (J Γ (P Γ x)))
    (z : invariantCore Γ) :
    J Γ ((actualGaussWord Γ W).forward z) = W.forward (J Γ z) := by
  change J Γ (P Γ (W.forward (J Γ z))) = W.forward (J Γ z)
  rw [h, P_J]

/-- Finite fibers of the ACTUAL normalized raw spin labels: each
edge has finite spin and two magnetic labels bounded by N. -/
def boundedLabel (N : ℕ) := {s : Label // s.twiceJ ≤ N}

theorem boundedLabel_finite (N : ℕ) : Finite (boundedLabel N) := by
  let f : boundedLabel N → Fin (N+1) × Fin (N+1) × Fin (N+1) := fun s =>
    (⟨s.val.twiceJ,by have := s.property; omega⟩,
     ⟨s.val.src.val,by have := s.val.src.isLt; have := s.property; omega⟩,
     ⟨s.val.tgt.val,by have := s.val.tgt.isLt; have := s.property; omega⟩)
  apply Finite.of_injective f
  rintro ⟨⟨n,i,j⟩,hn⟩ ⟨⟨m,p,q⟩,hm⟩ h
  have he : n=m := congrArg (fun z => z.1.val) h
  subst m
  have hi : i=p := Fin.ext (congrArg (fun z => z.2.1.val) h)
  have hj : j=q := Fin.ext (congrArg (fun z => z.2.2.val) h)
  cases hi
  cases hj
  rfl

/-- Finite graph cap exhaustion is finite on the actual label type,
without assuming a spin-cut matrix dimension. -/
theorem rawFiniteCap (N : ℕ) : {s : E → Label | maxSpin (fun (s : E → Label) e => (s e).twiceJ) s ≤ N}.Finite := by
  let cap : (E → Label) → Nat := maxSpin (fun (s : E → Label) e => (s e).twiceJ)
  change ({s : E → Label | cap s ≤ N} : Set (E → Label)).Finite
  letI : Finite (boundedLabel N) := boundedLabel_finite N
  let f : {s : E → Label // cap s ≤ N} → (E → boundedLabel N) := fun s e =>
    ⟨s.val e, (Finset.le_sup (f := fun e => (s.val e).twiceJ) (Finset.mem_univ e)).trans s.property⟩
  letI : Finite {s : E → Label // cap s ≤ N} := Finite.of_injective f (by
    intro x y h
    apply Subtype.ext
    funext e
    exact congrArg Subtype.val (congrFun h e))
  exact Set.toFinite _

#print axioms projected_mem_preCore
#print axioms projection_mem_invariantCore
#print axioms J_P_adjoint
#print axioms P_J
#print axioms actualGauss_restriction
#print axioms boundedLabel_finite
#print axioms rawFiniteCap
end
end LQG.Canonical.HLLActualGaussSpinCore
