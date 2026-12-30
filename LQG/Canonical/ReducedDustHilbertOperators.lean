import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The actual Hilbert graph/domain step of the positive HLL dust
Hamiltonian (Han–Li–Liu arXiv:2005.00883v3, (31)–(38)).
Here operators are Mathlib `LinearPMap`s, not opaque self-adjointness
predicates. The common spin-core input records the finite-word formal
adjoint identity; spectral octic roots are a separate bridge. -/
namespace LQG.Canonical.ReducedDustHilbertOperators

open Set WithLp
open scoped InnerProductSpace
noncomputable section

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A densely defined formal adjoint is enough for closability; the
signed primitive does not need to be essentially self-adjoint. -/
theorem closable_of_dense_formalAdjoint (T : H →ₗ.[ℂ] K) (F : K →ₗ.[ℂ] H)
    (hF : Dense (F.domain : Set K)) (hp : T.IsFormalAdjoint F) : T.IsClosable := by
  have hle : T ≤ F.adjoint := hp.symm.le_adjoint hF
  exact (LinearPMap.adjoint_isClosed hF).isClosable.leIsClosable hle

/-- The actual graph closure extends the original finite word and still
has a dense domain. Both predicates are proved, not supplied. -/
theorem minimal_closed_primitive (T : H →ₗ.[ℂ] K) (F : K →ₗ.[ℂ] H)
    (hT : Dense (T.domain : Set H)) (hF : Dense (F.domain : Set K))
    (hp : T.IsFormalAdjoint F) :
    T.closure.IsClosed ∧ T ≤ T.closure ∧ Dense (T.closure.domain : Set H) := by
  have hc := closable_of_dense_formalAdjoint T F hF hp
  have hle := T.le_closure
  exact ⟨hc.closure_isClosed, hle, hT.mono hle.1⟩

/-- Exact common domain of the finite family of local positive-root
form factors. This is an intersection of actual linear domains. -/
def commonDomain {ι : Type*} (R : ι → H →ₗ.[ℂ] H) : Submodule ℂ H :=
  ⨅ i, (R i).domain

theorem mem_commonDomain {ι : Type*} (R : ι → H →ₗ.[ℂ] H) (x : H) :
    x ∈ commonDomain R ↔ ∀ i, x ∈ (R i).domain := by
  simp [commonDomain]

theorem dense_commonDomain {ι : Type*} (R : ι → H →ₗ.[ℂ] H)
    (D : Submodule ℂ H) (hD : Dense (D : Set H))
    (hin : ∀ i, D ≤ (R i).domain) : Dense (commonDomain R : Set H) := by
  apply hD.mono
  intro x hx
  exact (mem_commonDomain R x).2 (fun i => hin i hx)

variable {ι : Type*} [Fintype ι]

/-- Stack all local form factors in the genuine finite L² Hilbert
product; neither domain commutation nor a sum of unbounded operators
on their separate operator domains is imposed. -/
def stack (R : ι → H →ₗ.[ℂ] H) : H →ₗ.[ℂ] PiLp 2 (fun _ : ι => H) where
  domain := commonDomain R
  toFun := {
    toFun := fun x => toLp 2 (fun i => R i ⟨x.val, (mem_commonDomain R x.val).1 x.property i⟩)
    map_add' := by
      intro x y
      apply (WithLp.ext_iff 2).mpr
      funext i
      let a : (R i).domain := ⟨x.val,(mem_commonDomain R x.val).1 x.property i⟩
      let b : (R i).domain := ⟨y.val,(mem_commonDomain R y.val).1 y.property i⟩
      have he : (⟨(x+y).val,(mem_commonDomain R (x+y).val).1 (x+y).property i⟩ : (R i).domain) = a+b := by
        apply Subtype.ext
        simp [a,b]
      simp only [WithLp.ofLp_toLp, WithLp.ofLp_add, Pi.add_apply]
      rw [he]
      exact (R i).map_add a b
    map_smul' := by
      intro c x
      apply (WithLp.ext_iff 2).mpr
      funext i
      let a : (R i).domain := ⟨x.val,(mem_commonDomain R x.val).1 x.property i⟩
      have he : (⟨(c • x).val,(mem_commonDomain R (c • x).val).1 (c • x).property i⟩ : (R i).domain) = c • a := by
        apply Subtype.ext
        simp [a]
      simp only [WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply]
      rw [he]
      exact (R i).map_smul c a }

@[simp] theorem stack_domain (R : ι → H →ₗ.[ℂ] H) : (stack R).domain = commonDomain R := rfl

@[simp] theorem stack_apply (R : ι → H →ₗ.[ℂ] H) (x : (stack R).domain) (i : ι) :
    stack R x i = R i ⟨x.val, (mem_commonDomain R x.val).1 x.property i⟩ := rfl

/-- Graph closure is coordinatewise closedness, an exact finite product
argument for the true form-sum, not a guessed common graph core. -/
theorem stack_graph_iff (R : ι → H →ₗ.[ℂ] H) (x : H × PiLp 2 (fun _ : ι => H)) :
    x ∈ (stack R).graph ↔ ∀ i, (x.1, x.2 i) ∈ (R i).graph := by
  constructor
  · intro hx i
    obtain ⟨y, hy, hxy⟩ := (LinearPMap.mem_graph_iff _).1 hx
    refine (LinearPMap.mem_graph_iff _).2 ⟨⟨y.val, (mem_commonDomain R y.val).1 y.property i⟩, hy, ?_⟩
    exact congrArg (fun z : PiLp 2 (fun _ : ι => H) => z i) hxy
  · intro hx
    have hdom : x.1 ∈ commonDomain R := (mem_commonDomain R _).2 (fun i =>
      (R i).mem_domain_of_mem_graph (hx i))
    refine (LinearPMap.mem_graph_iff _).2 ⟨⟨x.1, hdom⟩, rfl, ?_⟩
    apply (WithLp.ext_iff 2).mpr
    funext i
    obtain ⟨y, hy, hyi⟩ := (LinearPMap.mem_graph_iff _).1 (hx i)
    have he : (⟨x.1, (mem_commonDomain R x.1).1 hdom i⟩ : (R i).domain) = y := Subtype.ext hy.symm
    exact (congrArg (fun z : (R i).domain => R i z) he).trans hyi

theorem stack_closed (R : ι → H →ₗ.[ℂ] H) (hR : ∀ i, (R i).IsClosed) :
    (stack R).IsClosed := by
  change IsClosed ((stack R).graph : Set (H × PiLp 2 (fun _ : ι => H)))
  have hh : ((stack R).graph : Set (H × PiLp 2 (fun _ : ι => H))) =
      ⋂ i, (fun x : H × PiLp 2 (fun _ : ι => H) => (x.1, x.2 i)) ⁻¹' ((R i).graph : Set (H × H)) := by
    ext x
    exact (stack_graph_iff R x).trans (by simp)
  rw [hh]
  apply isClosed_iInter
  intro i
  exact (hR i : IsClosed ((R i).graph : Set (H × H))).preimage
    (continuous_fst.prodMk ((PiLp.continuous_apply 2 (fun _ : ι => H) i).comp continuous_snd))

/-- Genuine inner product of the stacked operator: the form is exactly
Σ_v ⟪R_v x,R_v y⟫ in the finite L² product. -/
theorem stack_inner (R : ι → H →ₗ.[ℂ] H) (x y : (stack R).domain) :
    inner ℂ (stack R x) (stack R y) = ∑ i,
      inner ℂ (R i ⟨x.val, (mem_commonDomain R x.val).1 x.property i⟩)
              (R i ⟨y.val, (mem_commonDomain R y.val).1 y.property i⟩) := by
  rw [PiLp.inner_apply]
  rfl

#print axioms closable_of_dense_formalAdjoint
#print axioms minimal_closed_primitive
#print axioms dense_commonDomain
#print axioms stack_graph_iff
#print axioms stack_closed
#print axioms stack_inner
end
end LQG.Canonical.ReducedDustHilbertOperators
