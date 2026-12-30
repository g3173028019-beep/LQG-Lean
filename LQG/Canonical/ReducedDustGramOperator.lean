import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! Exact closed densely defined Gram operators, with all domains
represented by actual `LinearPMap` graphs. The Gram construction takes no
essential self-adjointness or self-adjoint extension of its signed input. -/
namespace LQG.Canonical.ReducedDustGramOperator

open Set WithLp
open scoped InnerProductSpace
noncomputable section
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The product graph T* T includes the full intermediate graph, not a
finite square truncation or arbitrary common operator restriction. -/
def gramGraph (T : H →ₗ.[ℂ] K) : Submodule ℂ (H × H) where
  carrier := {p | ∃ y : K, (p.1,y) ∈ T.graph ∧ (y,p.2) ∈ T.adjoint.graph}
  zero_mem' := ⟨0, T.graph.zero_mem, T.adjoint.graph.zero_mem⟩
  add_mem' := by
    rintro p q ⟨y, hy, hy'⟩ ⟨z, hz, hz'⟩
    exact ⟨y+z, T.graph.add_mem hy hz, T.adjoint.graph.add_mem hy' hz'⟩
  smul_mem' := by
    intro c p hp
    obtain ⟨y,hy,hy'⟩ := hp
    exact ⟨c • y, T.graph.smul_mem c hy, T.adjoint.graph.smul_mem c hy'⟩

def gram (T : H →ₗ.[ℂ] K) : H →ₗ.[ℂ] H := (gramGraph T).toLinearPMap

@[simp] theorem mem_gramGraph (T : H →ₗ.[ℂ] K) (x z : H) :
    (x,z) ∈ gramGraph T ↔ ∃ y : K, (x,y) ∈ T.graph ∧ (y,z) ∈ T.adjoint.graph := Iff.rfl

theorem gram_actual_graph (T : H →ₗ.[ℂ] K) : (gram T).graph = gramGraph T := by
  unfold gram
  apply Submodule.toLinearPMap_graph_eq
  rintro ⟨x,z⟩ ⟨y,hy,hy'⟩ hx
  have hzero := T.graph_fst_eq_zero_snd hy hx
  exact T.adjoint.graph_fst_eq_zero_snd hy' hzero

/-- Exact Gram inner-product pairing, derived from the real Hilbert
adjoint on its genuine graph. -/
theorem gram_pairing (T : H →ₗ.[ℂ] K) (hT : Dense (T.domain : Set H))
    {x z u w : H} {y v : K}
    (hx : (x,y) ∈ T.graph) (hz : (y,z) ∈ T.adjoint.graph)
    (hu : (u,v) ∈ T.graph) (hw : (v,w) ∈ T.adjoint.graph) :
    inner ℂ z u = inner ℂ y v ∧ inner ℂ x w = inner ℂ y v := by
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint hT] at hz hw
  have h1 := (Submodule.mem_adjoint_iff _ _).1 hz u v hu
  have h2 := (Submodule.mem_adjoint_iff _ _).1 hw x y hx
  have h1' : inner ℂ v y = inner ℂ u z := sub_eq_zero.mp h1
  have h2' : inner ℂ y v = inner ℂ x w := sub_eq_zero.mp h2
  constructor
  · rw [← inner_conj_symm, ← h1', inner_conj_symm]
  · exact h2'.symm

theorem gram_symmetric (T : H →ₗ.[ℂ] K) (hT : Dense (T.domain : Set H)) :
    (gram T).IsFormalAdjoint (gram T) := by
  intro x u
  have gx := (gram T).mem_graph x
  have gu := (gram T).mem_graph u
  rw [gram_actual_graph] at gx gu
  obtain ⟨y, hx, hz⟩ := gx
  obtain ⟨v, hu, hw⟩ := gu
  exact (gram_pairing T hT hx hz hu hw).1.trans (gram_pairing T hT hx hz hu hw).2.symm

theorem gram_nonnegative (T : H →ₗ.[ℂ] K) (hT : Dense (T.domain : Set H))
    (x : (gram T).domain) : 0 ≤ (inner ℂ x.val (gram T x)).re := by
  have gx := (gram T).mem_graph x
  rw [gram_actual_graph] at gx
  obtain ⟨y, hx, hz⟩ := gx
  rw [(gram_pairing T hT hx hz hx hz).2]
  exact @inner_self_nonneg ℂ K _ _ _ y

/-- Orthogonal decomposition of (b,0) along the actual closed graph
is the resolvent equation (I+T*T)x=b. No resolvent hypothesis for T*T. -/
theorem gram_shift_surjective (T : H →ₗ.[ℂ] K) (hT : Dense (T.domain : Set H))
    (hc : T.IsClosed) (b : H) : ∃ x : (gram T).domain, x.val + gram T x = b := by
  let G : Submodule ℂ (WithLp 2 (H × K)) :=
    T.graph.map (WithLp.linearEquiv 2 ℂ (H × K)).symm.toLinearMap
  have hg : IsClosed (G : Set (WithLp 2 (H × K))) := by
    change IsClosed ((T.graph.map (WithLp.linearEquiv 2 ℂ (H × K)).symm.toLinearMap :
      Submodule ℂ (WithLp 2 (H × K))) : Set (WithLp 2 (H × K)))
    rw [Submodule.map_coe, LinearEquiv.coe_toLinearMap, LinearEquiv.image_eq_preimage_symm]
    exact (hc : IsClosed (T.graph : Set (H × K))).preimage (WithLp.prod_continuous_ofLp _ _ _)
  letI : CompleteSpace G := hg.completeSpace_coe
  let p := G.orthogonalProjectionOnto (toLp 2 (b,0))
  let a := (ofLp p.val).1
  let y := (ofLp p.val).2
  have hp : (a,y) ∈ T.graph := by
    obtain ⟨q,hq,hqp⟩ := Submodule.mem_map.mp p.property
    have e : q = ofLp p.val := by
      exact congrArg (ofLp : WithLp 2 (H × K) → H × K) hqp
    simpa [a,y, e] using hq
  have horth : toLp 2 (b,0) - p.val ∈ Gᗮ := by
    exact G.sub_starProjection_mem_orthogonal _
  have hza : (y,b-a) ∈ T.adjoint.graph := by
    rw [LinearPMap.adjoint_graph_eq_graph_adjoint hT]
    apply (Submodule.mem_adjoint_iff _ _).2
    intro c d hd
    have hmem : toLp 2 (c,d) ∈ G := by
      apply Submodule.mem_map.mpr
      exact ⟨(c,d), hd, rfl⟩
    have he := (Submodule.mem_orthogonal _ _).1 horth _ hmem
    change inner ℂ (toLp 2 (c,d)) (toLp 2 (b,0) - p.val) = 0 at he
    rw [inner_sub_right, WithLp.prod_inner_apply, WithLp.prod_inner_apply] at he
    change inner ℂ c b + inner ℂ d 0 - (inner ℂ c a + inner ℂ d y) = 0 at he
    rw [inner_zero_right, add_zero] at he
    rw [inner_sub_right]
    rw [sub_eq_zero.mp he, add_sub_cancel_left, sub_self]
  have hA : (a,b-a) ∈ (gram T).graph := by
    rw [gram_actual_graph]
    exact ⟨y,hp,hza⟩
  have ha := LinearPMap.mem_domain_of_mem_graph hA
  refine ⟨⟨a,ha⟩, ?_⟩
  have he := (LinearPMap.image_iff ha).2 hA
  rw [← he]
  abel

/-- Density of the Gram domain follows from the proved surjectivity
and positivity; no domain-density axiom for the square. -/
theorem gram_dense_domain (T : H →ₗ.[ℂ] K) (hT : Dense (T.domain : Set H))
    (hc : T.IsClosed) : Dense ((gram T).domain : Set H) := by
  let D := (gram T).domain
  have hbot : Dᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro b hb
    obtain ⟨x, hx⟩ := gram_shift_surjective T hT hc b
    have horth := (Submodule.mem_orthogonal D b).1 hb x.val x.property
    rw [← hx, inner_add_right] at horth
    have hn := gram_nonnegative T hT x
    have hnorm : ‖x.val‖ ^ 2 = 0 := by
      have he := congrArg Complex.re horth
      simp only [Complex.add_re, Complex.zero_re] at he
      rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
      exact ((add_eq_zero_iff_of_nonneg (@inner_self_nonneg ℂ H _ _ _ x.val) hn).mp he).1
    have hx0 : x.val = 0 := by
      have hn0 : ‖x.val‖ * ‖x.val‖ = 0 := by simpa [pow_two] using hnorm
      exact norm_eq_zero.mp (mul_self_eq_zero.mp hn0)
    have hxzero : x = 0 := Subtype.ext hx0
    rw [hxzero] at hx
    have hb0 : b = 0 := by simpa using hx.symm
    simpa [hb0]
  have hclosed : IsClosed (D.topologicalClosure : Set H) := D.isClosed_topologicalClosure
  letI : CompleteSpace D.topologicalClosure := hclosed.completeSpace_coe
  have htop : D.topologicalClosure = ⊤ := by
    apply (Submodule.orthogonal_eq_bot_iff).1
    rw [Submodule.orthogonal_closure, hbot]
  rw [dense_iff_closure_eq]
  change closure (D : Set H) = univ
  exact congrArg (fun S : Submodule ℂ H => (S : Set H)) htop

/-- A closed densely defined Gram is self-adjoint. The reverse graph
inclusion follows by testing the residual against the entire range of
I+T*T, derived above. -/
theorem gram_selfAdjoint (T : H →ₗ.[ℂ] K) (hT : Dense (T.domain : Set H))
    (hc : T.IsClosed) : IsSelfAdjoint (gram T) := by
  let A := gram T
  have hd : Dense (A.domain : Set H) := gram_dense_domain T hT hc
  have hs : A.IsFormalAdjoint A := gram_symmetric T hT
  have hle : A ≤ A.adjoint := hs.le_adjoint hd
  apply LinearPMap.isSelfAdjoint_def.mpr
  apply le_antisymm _ hle
  apply LinearPMap.le_of_le_graph
  intro p hp
  obtain ⟨y, hy, hy'⟩ := (LinearPMap.mem_graph_iff A.adjoint).1 hp
  obtain ⟨x, hx⟩ := gram_shift_surjective T hT hc (y.val + A.adjoint y)
  have hzero : ∀ z : A.domain, inner ℂ (z.val + A z) (y.val - x.val) = 0 := by
    intro z
    rw [inner_add_left, inner_sub_right, inner_sub_right,
      (LinearPMap.adjoint_isFormalAdjoint hd).symm z y, hs z x]
    have hh := congrArg (inner ℂ z.val) hx
    simp only [inner_add_right] at hh
    change inner ℂ z.val y.val - inner ℂ z.val x.val +
      (inner ℂ z.val (A.adjoint y) - inner ℂ z.val (A x)) = 0
    rw [sub_add_sub_comm, ← hh, sub_self]
  obtain ⟨z, hz⟩ := gram_shift_surjective T hT hc (y.val - x.val)
  have he := hzero z
  rw [hz, inner_self_eq_zero] at he
  have heq : y.val = x.val := sub_eq_zero.mp he
  have hAx : A.adjoint y = A x := by
    have hh := hx
    rw [← heq] at hh
    exact (add_left_cancel hh).symm
  refine (LinearPMap.mem_graph_iff A).2 ⟨x, ?_, ?_⟩
  · exact heq.symm.trans hy
  · exact hAx.symm.trans hy'

#print axioms gram_actual_graph
#print axioms gram_pairing
#print axioms gram_symmetric
#print axioms gram_nonnegative
#print axioms gram_shift_surjective
#print axioms gram_dense_domain
#print axioms gram_selfAdjoint
end
end LQG.Canonical.ReducedDustGramOperator
