import LQG.Kinematics.GaussSpinBlocks
/-! A complete orthonormal spin-network basis of the finite-graph Gauss
Hilbert space, not the overcomplete family of all projected magnetic
states. Degeneracy is the product of actual local SU(2) character integrals.
The finite choice of orthonormal intertwiner frame is not canonical. -/
noncomputable section
namespace LQG.Kinematics.Graph.Spin.Block
open PW Finset MeasureTheory
open scoped InnerProductSpace
variable {V E : Type*} [Fintype V] [Fintype E] (Γ : Graph V E)
attribute [local instance] Classical.decEq

theorem projections_orthogonal {n m : E→ℕ} (h : n≠m) (p : Indices n) (q : Indices m) :
    inner ℂ (projected Γ n p) (projected Γ m q) = 0 := by
  change inner ℂ (projected Γ n p : Space E) (projected Γ m q : Space E) = 0
  simp only [projected_expansion,sum_inner,inner_sum,inner_smul_left,inner_smul_right,orthogonal h,mul_zero,sum_const_zero]

theorem sectors_orthogonal {n m : E→ℕ} (h : n≠m) (x : sector Γ n) (y : sector Γ m) :
    inner ℂ (x.val) (y.val)=0 := by
  have left (z : Γ.gaussSpace) (hz : z∈sector Γ n) (q : Indices m) : inner ℂ z (projected Γ m q)=0 := by
    induction hz using Submodule.span_induction with
    | mem z H => obtain ⟨p,rfl⟩ := H; exact projections_orthogonal Γ h p q
    | zero => simp
    | add z z' _ _ hz hz' => simp [inner_add_left,hz,hz']
    | smul c z _ hz => simp [inner_smul_left,hz]
  have right (v : Γ.gaussSpace) (hv : v∈sector Γ m) : inner ℂ x.val v=0 := by
    induction hv using Submodule.span_induction with
    | mem z H => obtain ⟨q,rfl⟩ := H; exact left _ x.property q
    | zero => simp
    | add z z' _ _ hz hz' => simp [inner_add_right,hz,hz']
    | smul c z _ hz => simp [inner_smul_right,hz]
  exact right _ y.property

abbrev Multiplet (n : E→ℕ) := Fin (Module.finrank ℂ (sector Γ n))
abbrev Index := (n : E→ℕ) × Multiplet Γ n
def frame (n : E→ℕ) := stdOrthonormalBasis ℂ (sector Γ n)
def network (s : Index Γ) : Γ.gaussSpace := (frame Γ s.1 s.2).val

theorem networks_orthonormal : Orthonormal ℂ (network Γ) := by
  rw [orthonormal_iff_ite]; rintro ⟨n,i⟩ ⟨m,j⟩
  by_cases h : n=m
  · subst m
    change inner ℂ (frame Γ n i) (frame Γ n j) = _
    rw [orthonormal_iff_ite.mp (frame Γ n).orthonormal]; simp
  · have ne : (⟨n,i⟩ : Index Γ) ≠ ⟨m,j⟩ := fun e => h (congrArg Sigma.fst e)
    rw [ite_eq_right ne]; exact sectors_orthogonal Γ h _ _

theorem networks_total : ⊤ ≤ (Submodule.span ℂ (Set.range (network Γ))).topologicalClosure := by
  let A := Submodule.span ℂ (Set.range (network Γ))
  let K := A.topologicalClosure
  let P := Γ.gaussSpace.orthogonalProjectionOnto
  have all_sector (n : E→ℕ) (z : sector Γ n) : z.val ∈ A := by
    have hz : (∑ i, (frame Γ n).repr z i • (frame Γ n i).val) = z.val := by
      simpa using congrArg Subtype.val ((frame Γ n).sum_repr z)
    rw [← hz]; exact A.sum_mem (fun i _ => A.smul_mem _ (Submodule.subset_span ⟨⟨n,i⟩,rfl⟩))
  have s1 : Submodule.span ℂ (Set.range (state E)) ≤ K.comap P.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro x ⟨s,rfl⟩; obtain ⟨n,p,hp⟩ := every_mode s; rw [hp]
    change projected Γ n p ∈ K
    exact A.le_topologicalClosure (all_sector n ⟨_,Submodule.subset_span ⟨p,rfl⟩⟩)
  have all (x : Space E) : P x ∈ K :=
    closure_minimal s1 (A.isClosed_topologicalClosure.preimage P.continuous) (state_total E (show x∈(⊤ : Submodule ℂ (Space E)) from trivial))
  intro y _; simpa only [P,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] using all y.val

def gaussBasis : HilbertBasis (Index Γ) ℂ Γ.gaussSpace := HilbertBasis.mk (networks_orthonormal Γ) (networks_total Γ)
@[simp] theorem gaussBasis_apply (s : Index Γ) : gaussBasis Γ s = network Γ s := by rw [gaussBasis,HilbertBasis.coe_mk]
theorem graph_invariant_parseval (ψ : Γ.gaussSpace) : ∑' s, ‖inner ℂ (network Γ s) ψ‖^2 = ‖ψ‖^2 := by
  simpa using (gaussBasis Γ).tsum_norm_inner_sq ψ

theorem number_at_spins (n : E→ℕ) : (Fintype.card (Multiplet Γ n):ℂ) =
    ∏ v, ∫ u, vertexCharacter Γ n v u ∂H := by
  rw [Fintype.card_fin,dimension,vertex_factorized_dimension]

#print axioms gaussBasis
#print axioms number_at_spins
#print axioms graph_invariant_parseval
end LQG.Kinematics.Graph.Spin.Block
