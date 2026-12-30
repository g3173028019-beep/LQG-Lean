import Mathlib.Analysis.InnerProductSpace.l2Space
/-! Assemble an orthonormal Hilbert basis from closed orthogonal spectral
subspaces, allowing arbitrary (uncountable) multiplicity and empty grades. -/
noncomputable section
namespace LQG.Kinematics.Assembly
open scoped InnerProductSpace
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
variable {R H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (G:R→Submodule ℂ H) [∀r,CompleteSpace (G r)]
def fibre (r:R):=(exists_hilbertBasis ℂ (G r)).choose
def localBasis (r:R) : HilbertBasis (fibre G r) ℂ (G r) :=
  (exists_hilbertBasis ℂ (G r)).choose_spec.choose
abbrev Index:=(r:R) × fibre G r
def state (i:Index G):H:=(localBasis G i.1 i.2).val
variable (orth:∀{r s:R},r≠s→∀ (u:G r) (v:G s),inner ℂ u.val v.val=0)
include orth in
theorem orthonormal : Orthonormal ℂ (state G) := by
  rw [orthonormal_iff_ite]; rintro ⟨m,i⟩ ⟨k,j⟩
  by_cases eq:m=k
  · subst k
    change inner ℂ (localBasis G m i) (localBasis G m j)=_
    rw [orthonormal_iff_ite.mp (localBasis G m).orthonormal]
    by_cases ij:i=j <;> simp [ij]
  · have unequal : (⟨m,i⟩:Index G)≠⟨k,j⟩:=fun e=>eq (congrArg Sigma.fst e)
    rw [ite_eq_right unequal]; exact orth eq _ _
variable (detect:∀z:H,(∀r,∀v:G r,inner ℂ z v.val=0)→z=0)
include detect in
theorem invisible (z:H) (hv:∀i,inner ℂ z (state G i)=0) : z=0 := by
  apply detect; intro m v
  let b : HilbertBasis (fibre G m) ℂ (G m) := localBasis G m
  let Z : G m →L[ℂ] ℂ := (innerSL ℂ z).comp (G m).subtypeL
  have inc:Submodule.span ℂ (Set.range b)≤Z.ker := by
    apply Submodule.span_le.mpr;rintro _ ⟨j,rfl⟩;exact hv ⟨m,j⟩
  have all:=(Submodule.span ℂ (Set.range b)).topologicalClosure_minimal inc Z.isClosed_ker
  rw [b.dense_span] at all;exact all (show v∈(⊤:Submodule ℂ (G m)) from trivial)
def basis : HilbertBasis (Index G) ℂ H := HilbertBasis.mkOfOrthogonalEqBot (orthonormal G orth) (by
  apply eq_bot_iff.mpr;intro z hz;apply invisible G detect z;intro i
  exact inner_eq_zero_symm.mp (hz _ (Submodule.subset_span ⟨i,rfl⟩)))
@[simp] theorem basis_apply (i:Index G) : basis G orth detect i=state G i := by
  rw [basis,HilbertBasis.coe_mkOfOrthogonalEqBot]
theorem mem_grade (i:Index G) : basis G orth detect i∈G i.1 := by
  rw [basis_apply];exact (localBasis G i.1 i.2).property
#print axioms mem_grade
end LQG.Kinematics.Assembly
