import LQG.Kinematics.DiagonalFluxDomain
/-! If a whole orthonormal basis of a closed subspace consists of actual
real eigenmodes of a self-adjoint operator, its restriction has exactly the
diagonal graph on its maximal domain. Includes domain preservation, not
just equality on finite linear combinations. -/
noncomputable section
namespace LQG.Kinematics.Diagonal
open scoped InnerProductSpace LinearPMap
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (K : Submodule ℂ H) [CompleteSpace K] (A : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint A)
variable (b : HilbertBasis ι ℂ K) (w : ι→ℝ)
variable (eig : ∀ i, ((b i).val,(w i:ℂ) • (b i).val) ∈ A.graph)

include sa eig

theorem lift_graph (x : (op b w).domain) : ((x.val:K).val, (op b w x).val) ∈ A.graph := by
  let lift : K×K → H×H := fun z => (z.1.val,z.2.val)
  have hc : Continuous lift := (continuous_subtypeVal.comp continuous_fst).prodMk
    (continuous_subtypeVal.comp continuous_snd)
  have closed : IsClosed (lift ⁻¹' (A.graph:Set (H×H))) := sa.isClosed.preimage hc
  have hb := (b.hasSum_repr (x:K)).prodMk (b.hasSum_repr (op b w x))
  apply closed.mem_of_tendsto hb (Filter.Eventually.of_forall ?_)
  intro S
  change (∑ i ∈ S, (b.repr (x:K) i • b i,b.repr (op b w x) i • b i)) ∈ lift ⁻¹' (A.graph:Set (H×H))
  rw [← prod_mk_sum]
  change ((∑ i ∈ S, b.repr (x:K) i • b i : K).val,(∑ i ∈ S, b.repr (op b w x) i • b i : K).val) ∈ A.graph
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower]
  rw [prod_mk_sum]
  apply A.graph.sum_mem
  intro i _
  have coef : b.repr (op b w x) i = (w i:ℂ)*b.repr (x:K) i := by
    simpa only [b.repr_apply_apply] using coefficients b w x i
  simpa only [Prod.smul_mk,smul_smul,coef,mul_comm (b.repr (x:K) i)] using A.graph.smul_mem (b.repr (x:K) i) (eig i)

theorem project_graph (x : A.domain) : (K.orthogonalProjectionOnto x.val, K.orthogonalProjectionOnto (A x)) ∈ (op b w).graph := by
  have spec : Matches b w (K.orthogonalProjectionOnto x.val) (K.orthogonalProjectionOnto (A x)) := by
    intro i
    obtain ⟨v,hv,ha⟩ := A.mem_graph_iff.mp (eig i)
    have form : A.IsFormalAdjoint A := by
      have hf := LinearPMap.adjoint_isFormalAdjoint sa.dense_domain
      rwa [LinearPMap.isSelfAdjoint_def.mp sa] at hf
    have h := form v x
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    change v.val=(b i).val at hv
    change A v = (w i:ℂ) • (b i).val at ha
    rw [← hv,← h,ha,← hv,inner_smul_left,Complex.conj_ofReal]
  let z : (op b w).domain := ⟨_,⟨_,spec⟩⟩
  exact (op b w).mem_graph_iff.mpr ⟨z,rfl,unique b w (coefficients b w z) spec⟩

theorem exact_restriction (x : K) : x.val ∈ A.domain ↔ x ∈ (op b w).domain := by
  constructor
  · intro hx
    have h := project_graph K A sa b w eig ⟨x.val,hx⟩
    rw [show K.orthogonalProjectionOnto (⟨x.val,hx⟩ : A.domain).val=x from Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x] at h
    exact LinearPMap.mem_domain_of_mem_graph h
  · intro hx; exact LinearPMap.mem_domain_of_mem_graph (lift_graph K A sa b w eig ⟨x,hx⟩)

theorem preserves_domain_and_commutes (x : A.domain) :
    (K.starProjection x.val,K.starProjection (A x)) ∈ A.graph := by
  obtain ⟨z,hx,hy⟩ := (op b w).mem_graph_iff.mp (project_graph K A sa b w eig x)
  simpa only [hx,hy,Submodule.starProjection_apply] using lift_graph K A sa b w eig z

#print axioms lift_graph
#print axioms exact_restriction
#print axioms preserves_domain_and_commutes
end LQG.Kinematics.Diagonal
