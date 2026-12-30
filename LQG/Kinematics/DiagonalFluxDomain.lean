import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! Real diagonal observables on an actual Hilbert basis, with their maximal
weighted domain. Testing the adjoint identity on the basis proves that even
the operator restricted to finite superpositions has this same adjoint. -/
noncomputable section
namespace LQG.Kinematics.Diagonal
open scoped InnerProductSpace LinearPMap
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (b : HilbertBasis ι ℂ H) (w : ι → ℝ)
def Matches (x y : H) : Prop := ∀ i, inner ℂ (b i) y = (w i : ℂ)*inner ℂ (b i) x

theorem unique {x y z : H} (h : Matches b w x y) (k : Matches b w x z) : y=z := by
  apply b.repr.injective
  ext i
  simpa only [b.repr_apply_apply] using (h i).trans (k i).symm

theorem add_graph {x y x' y' : H} (h : Matches b w x y) (k : Matches b w x' y') :
    Matches b w (x+x') (y+y') := by
  intro i; rw [inner_add_right,inner_add_right,h i,k i,mul_add]

theorem smul_graph {x y : H} (h : Matches b w x y) (c : ℂ) : Matches b w (c • x) (c • y) := by
  intro i; rw [inner_smul_right,inner_smul_right,h i,mul_left_comm]

def domain : Submodule ℂ H where
  carrier := {x | ∃ y, Matches b w x y}
  zero_mem' := ⟨0,fun i => by simp⟩
  add_mem' := fun ⟨_,hy⟩ ⟨_,hz⟩ => ⟨_,add_graph b w hy hz⟩
  smul_mem' := fun c _ ⟨_,hy⟩ => ⟨_,smul_graph b w hy c⟩

def value (x : domain b w) : H := Classical.choose x.property
theorem spec (x : domain b w) : Matches b w x (value b w x) := Classical.choose_spec x.property

def op : H →ₗ.[ℂ] H where
  domain := domain b w
  toFun := { toFun := value b w
             map_add' := fun x y => unique b w (spec b w (x+y)) (add_graph b w (spec b w x) (spec b w y))
             map_smul' := fun c x => unique b w (spec b w (c • x)) (smul_graph b w (spec b w x) c) }

theorem coefficients (x : (op b w).domain) : Matches b w x (op b w x) := spec b w x

theorem mode (i : ι) : Matches b w (b i) ((w i : ℂ) • b i) := by
  classical
  intro j
  by_cases h : j=i
  · subst j; rw [inner_smul_right]
  · rw [inner_smul_right]; simp [orthonormal_iff_ite.mp b.orthonormal,h]

theorem mode_mem (i : ι) : b i ∈ (op b w).domain := ⟨_,mode b w i⟩
theorem mode_eval (i : ι) :
    op b w ⟨b i,mode_mem b w i⟩ = (w i : ℂ) • b i :=
  unique b w (coefficients b w _) (mode b w i)

theorem span_le : Submodule.span ℂ (Set.range b) ≤ (op b w).domain :=
  Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact mode_mem b w i)

theorem dense_domain : Dense ((op b w).domain : Set H) :=
  (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span).mono (span_le b w)

theorem conjugate_spec (x : (op b w).domain) (i : ι) :
    inner ℂ (op b w x) (b i) = (w i : ℂ)*inner ℂ (x : H) (b i) := by
  have h := congrArg (starRingEnd ℂ) (coefficients b w x i)
  simpa only [map_mul,inner_conj_symm,Complex.conj_ofReal] using h

theorem formal : (op b w).IsFormalAdjoint (op b w) := by
  intro x y
  rw [← b.tsum_inner_mul_inner (op b w x) (y:H),← b.tsum_inner_mul_inner (x:H) (op b w y)]
  apply tsum_congr; intro i
  rw [conjugate_spec,coefficients b w y i]; ring

/-- Testing an adjoint against every eigenmode already characterises its
entire graph, even if the test operator's domain only contains finite sums. -/
theorem adjoint_le_of_modes (T : H →ₗ.[ℂ] H) (hD : Dense (T.domain : Set H))
    (hm : ∀ i, b i ∈ T.domain) (hv : ∀ i, T ⟨b i,hm i⟩ = (w i : ℂ) • b i) :
    T.adjoint ≤ op b w := by
  have h (x : T.adjoint.domain) : Matches b w x (T.adjoint x) := by
    intro i
    have test := LinearPMap.adjoint_isFormalAdjoint hD x ⟨b i,hm i⟩
    rw [hv i,inner_smul_right] at test
    simpa only [inner_conj_symm,map_mul,Complex.conj_ofReal] using congrArg (starRingEnd ℂ) test
  refine ⟨fun x hx => ⟨_,h ⟨x,hx⟩⟩,?_⟩
  intro x y eq
  apply unique b w (h x)
  rw [eq]
  exact coefficients b w y

theorem selfAdjoint : IsSelfAdjoint (op b w) := by
  rw [LinearPMap.isSelfAdjoint_def]
  exact le_antisymm (adjoint_le_of_modes b w _ (dense_domain b w) (mode_mem b w) (mode_eval b w))
    ((formal b w).le_adjoint (dense_domain b w))

def core : H →ₗ.[ℂ] H := (op b w).domRestrict (Submodule.span ℂ (Set.range b))
theorem core_domain : (core b w).domain = Submodule.span ℂ (Set.range b) :=
  inf_eq_left.mpr (span_le b w)
theorem core_adjoint : (core b w).adjoint = op b w := by
  have hd : Dense ((core b w).domain : Set H) := by rw [core_domain]; exact Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span
  have hm (i : ι) : b i ∈ (core b w).domain := by rw [core_domain]; exact Submodule.subset_span ⟨i,rfl⟩
  have hle : core b w ≤ op b w := LinearPMap.domRestrict_le
  have hv (i : ι) : core b w ⟨b i,hm i⟩ = (w i : ℂ) • b i := by
    exact (hle.2 (y := ⟨b i,mode_mem b w i⟩) rfl).trans (mode_eval b w i)
  apply le_antisymm (adjoint_le_of_modes b w _ hd hm hv)
  apply LinearPMap.IsFormalAdjoint.le_adjoint hd
  intro x y
  have hx := LinearPMap.apply_comp_inclusion hle x
  rw [hx]
  exact formal b w _ y

theorem weighted_domain (x : H) :
    x ∈ (op b w).domain ↔ Memℓp (fun i => (w i : ℂ)*b.repr x i) 2 := by
  constructor
  · rintro ⟨y,hy⟩
    have eq : (fun i => (w i : ℂ)*b.repr x i) = (b.repr y : ι → ℂ) := by
      funext i; simpa only [b.repr_apply_apply] using (hy i).symm
    rw [eq]; exact (b.repr y).memℓp'
  · intro h
    let a : lp (fun _ : ι => ℂ) 2 := ⟨_,h⟩
    refine ⟨b.repr.symm a,?_⟩
    intro i
    rw [← b.repr_apply_apply, b.repr.apply_symm_apply,← b.repr_apply_apply]
    rfl

theorem core_graph_closure : (core b w).graph.topologicalClosure = (op b w).graph := by
  have hle : core b w ≤ op b w := LinearPMap.domRestrict_le
  apply le_antisymm ((core b w).graph.topologicalClosure_minimal (LinearPMap.le_graph_iff.mpr hle)
    (selfAdjoint b w).isClosed)
  rintro z hz
  obtain ⟨x,rfl⟩ := (op b w).mem_graph_iff'.mp hz
  have both := (b.hasSum_repr (x:H)).prodMk (b.hasSum_repr (op b w x))
  apply mem_closure_of_tendsto both (Filter.Eventually.of_forall ?_)
  intro S
  apply Submodule.sum_mem
  intro i _
  have hm : b i ∈ (core b w).domain := by rw [core_domain]; exact Submodule.subset_span ⟨i,rfl⟩
  have he : core b w ⟨b i,hm⟩ = (w i : ℂ) • b i :=
    (hle.2 (y := ⟨b i,mode_mem b w i⟩) rfl).trans (mode_eval b w i)
  have hk := (core b w).graph.smul_mem (b.repr (x:H) i) ((core b w).mem_graph ⟨b i,hm⟩)
  rw [he] at hk
  change (b.repr (x:H) i • b i, b.repr (op b w x) i • b i) ∈ _ 
  have heq : b.repr (op b w x) i = (w i : ℂ)*b.repr (x:H) i := by
    simpa only [b.repr_apply_apply] using coefficients b w x i
  simpa only [Prod.smul_mk,smul_smul,heq,mul_comm (b.repr (x:H) i)] using hk

#print axioms weighted_domain
#print axioms core_graph_closure
#print axioms selfAdjoint
#print axioms core_adjoint
end LQG.Kinematics.Diagonal
