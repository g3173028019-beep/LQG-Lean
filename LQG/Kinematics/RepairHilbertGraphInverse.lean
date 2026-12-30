import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! An actual Hilbert-space graph inverse, not a scalar or finite matrix
substitute. In the original QSD rate construction the bounded positive
injective sandwich J = C K C is the inverse of the unbounded elapsed-rate
operator. This leaf verifies density, self-adjointness, and positivity of
that operator with its exact range domain. It does not assert that the
separate time-integrated proper-time form is densely defined. -/
noncomputable section
namespace LQG.Kinematics.HilbertGraphInverse
open scoped InnerProductSpace LinearPMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

def Symmetric (J : H →L[ℂ] H) : Prop :=
  ∀ x y : H, inner ℂ (J x) y = inner ℂ x (J y)

def Positive (J : H →L[ℂ] H) : Prop :=
  ∀ x : H, 0 ≤ (inner ℂ x (J x)).re

def inverseGraph (J : H →L[ℂ] H) : Submodule ℂ (H × H) where
  carrier := {p | J p.2 = p.1}
  zero_mem' := by change J 0 = 0; exact map_zero J
  add_mem' := by
    intro p q hp hq
    change J p.2 = p.1 at hp
    change J q.2 = q.1 at hq
    change J (p.2 + q.2) = p.1 + q.1
    rw [map_add, hp, hq]
  smul_mem' := by
    intro c p hp
    change J p.2 = p.1 at hp
    change J (c • p.2) = c • p.1
    rw [map_smul, hp]

theorem mem_inverseGraph (J : H →L[ℂ] H) (x y : H) :
    (x,y) ∈ inverseGraph J ↔ J y = x := Iff.rfl

def inverseOp (J : H →L[ℂ] H) : H →ₗ.[ℂ] H :=
  (inverseGraph J).toLinearPMap

theorem inverse_graph (J : H →L[ℂ] H) (hJ : Function.Injective J) :
    (inverseOp J).graph = inverseGraph J := by
  apply Submodule.toLinearPMap_graph_eq
  rintro ⟨x,y⟩ h hx
  change x = 0 at hx
  change J y = x at h
  subst x
  exact hJ (h.trans (map_zero J).symm)

theorem inverse_domain (J : H →L[ℂ] H) (x : H) :
    x ∈ (inverseOp J).domain ↔ ∃ v : H, J v = x := by
  change x ∈ (inverseGraph J).map (LinearMap.fst ℂ H H) ↔ _
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨⟨a,v⟩,h,rfl⟩
    exact ⟨v,h⟩
  · rintro ⟨v,h⟩
    exact ⟨(x,v),h,rfl⟩

theorem inverse_spec (J : H →L[ℂ] H) (hJ : Function.Injective J)
    (x : (inverseOp J).domain) :
    J (inverseOp J x) = (x : H) := by
  have h := (inverseOp J).mem_graph x
  rw [inverse_graph J hJ] at h
  exact h

theorem inverse_eval (J : H →L[ℂ] H) (hJ : Function.Injective J) (v : H) :
    inverseOp J ⟨J v,(inverse_domain J _).mpr ⟨v,rfl⟩⟩ = v :=
  hJ (inverse_spec J hJ _)

/-- Dense range follows from genuine symmetric injectivity on the
complete Hilbert space; it is not a separate assumed spectral result. -/
theorem inverse_dense (J : H →L[ℂ] H) (hJ : Function.Injective J)
    (hs : Symmetric J) :
    Dense ((inverseOp J).domain : Set H) := by
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply (inverseOp J).domain.topologicalClosure.orthogonal_eq_bot_iff.mp
  apply eq_bot_iff.mpr
  intro z hz
  have Hzero (v : H) : inner ℂ v (J z) = 0 := by
    rw [← hs v z]
    exact Submodule.inner_right_of_mem_orthogonal
      ((inverseOp J).domain.le_topologicalClosure ((inverse_domain J _).mpr ⟨v,rfl⟩)) hz
  have hzero : J z = 0 := inner_self_eq_zero.mp (Hzero (J z))
  have hz' : z = 0 := hJ (hzero.trans (map_zero J).symm)
  rw [hz']
  exact zero_mem _

/-- The exact graph adjoint is the inverse graph itself. -/
theorem graph_adjoint (J : H →L[ℂ] H) (hs : Symmetric J) :
    (inverseGraph J).adjoint = inverseGraph J := by
  ext ⟨x,y⟩
  rw [Submodule.mem_adjoint_iff,mem_inverseGraph]
  constructor
  · intro h
    apply ext_inner_left ℂ
    intro t
    have he : inner ℂ t x = inner ℂ (J t) y :=
      sub_eq_zero.mp (h (J t) t (by rfl))
    rw [← hs t y, ← he]
  · intro h a b hb
    apply sub_eq_zero.mpr
    change J b = a at hb
    calc
      inner ℂ b x = inner ℂ b (J y) := by rw [h]
      _ = inner ℂ (J b) y := (hs b y).symm
      _ = inner ℂ a y := by rw [hb]

theorem inverse_selfadjoint (J : H →L[ℂ] H) (hJ : Function.Injective J)
    (hs : Symmetric J) : IsSelfAdjoint (inverseOp J) := by
  apply LinearPMap.isSelfAdjoint_def.mpr
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (inverse_dense J hJ hs),
    inverse_graph J hJ, graph_adjoint J hs]

theorem inverse_positive (J : H →L[ℂ] H) (hJ : Function.Injective J)
    (hs : Symmetric J) (hp : Positive J) (x : (inverseOp J).domain) :
    0 ≤ (inner ℂ (x : H) (inverseOp J x)).re := by
  rw [← inverse_spec J hJ x, hs]
  exact hp _

def sandwich (C K : H →L[ℂ] H) : H →L[ℂ] H :=
  C.comp (K.comp C)

theorem sandwich_symmetric (C K : H →L[ℂ] H)
    (hC : Symmetric C) (hK : Symmetric K) : Symmetric (sandwich C K) := by
  intro x y
  change inner ℂ (C (K (C x))) y = inner ℂ x (C (K (C y)))
  rw [hC,hK,hC]

theorem sandwich_injective (C K : H →L[ℂ] H)
    (hC : Function.Injective C) (hK : Function.Injective K) :
    Function.Injective (sandwich C K) := by
  intro x y h
  change C (K (C x)) = C (K (C y)) at h
  exact hC (hK (hC h))

theorem sandwich_form (C K : H →L[ℂ] H) (hC : Symmetric C) (x : H) :
    inner ℂ x (sandwich C K x) = inner ℂ (C x) (K (C x)) := by
  change inner ℂ x (C (K (C x))) = _
  rw [hC]

theorem sandwich_positive (C K : H →L[ℂ] H)
    (hC : Symmetric C) (hK : Positive K) : Positive (sandwich C K) := by
  intro x; rw [sandwich_form C K hC]; exact hK _

/-- Real coercivity of K implies injectivity; no bounded inverse is
assumed just to construct the original inverse sandwich. -/
theorem injective_of_coercive (K : H →L[ℂ] H) (m : ℝ) (hm : 0 < m)
    (hK : ∀ x : H, m * ‖x‖^2 ≤ (inner ℂ x (K x)).re) :
    Function.Injective K := by
  intro x y h
  have hk : K (x-y) = 0 := by rw [map_sub,h,sub_self]
  have hh := hK (x-y)
  rw [hk,inner_zero_right,Complex.zero_re] at hh
  have hz : ‖x-y‖ = 0 := by
    by_contra hn
    exact (not_lt_of_ge hh) (mul_pos hm (pow_pos (norm_pos_iff.mpr (norm_ne_zero_iff.mp hn)) _))
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

theorem sandwich_bounds (C K : H →L[ℂ] H) (hC : Symmetric C) (m M : ℝ)
    (hl : ∀ x : H, m * ‖x‖^2 ≤ (inner ℂ x (K x)).re)
    (hu : ∀ x : H, (inner ℂ x (K x)).re ≤ M * ‖x‖^2) (x : H) :
    m * ‖C x‖^2 ≤ (inner ℂ x (sandwich C K x)).re ∧
    (inner ℂ x (sandwich C K x)).re ≤ M * ‖C x‖^2 := by
  rw [sandwich_form C K hC]; exact ⟨hl _,hu _⟩

theorem rate_selfadjoint (C K : H →L[ℂ] H) (hC : Symmetric C)
    (hCi : Function.Injective C) (hK : Symmetric K)
    (m : ℝ) (hm : 0 < m)
    (hKm : ∀ x : H, m * ‖x‖^2 ≤ (inner ℂ x (K x)).re) :
    IsSelfAdjoint (inverseOp (sandwich C K)) :=
  inverse_selfadjoint _ (sandwich_injective C K hCi (injective_of_coercive K m hm hKm))
    (sandwich_symmetric C K hC hK)

#print axioms inverse_graph
#print axioms inverse_domain
#print axioms inverse_dense
#print axioms inverse_selfadjoint
#print axioms inverse_positive
#print axioms sandwich_bounds
#print axioms rate_selfadjoint
end LQG.Kinematics.HilbertGraphInverse
