import LQG.Canonical.HLLActualGaussSpinCore

/-! Exact original positive Hamiltonian joint zero sector from the
closed local signed primitive graphs and the true form sum. This is
the domain-sensitive equality in canonical-dust-physical-root-
approximation.md, section (1), not a comparison of finite matrices. -/
namespace LQG.Canonical.HLLActualPhysicalZeroSector
open Set WithLp
open scoped InnerProductSpace
open LQG.Canonical.ReducedDustHilbertOperators LQG.Canonical.ReducedDustGramOperator
open LQG.Canonical.ReducedDustActualPositiveHamiltonian
open LQG.Canonical.ReducedDustSpinCore LQG.Canonical.HLLNativeFiniteWords
noncomputable section
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {ι : Type*} [Fintype ι]

/-- No spurious signed Gram zero: exact equality of the zero fibers
of the actual unbounded graphs, with the signed domain retained. -/
theorem gram_graph_zero (T : H →ₗ.[ℂ] K) (hd : Dense (T.domain : Set H)) (x : H) :
    (x,0) ∈ (gram T).graph ↔ (x,0) ∈ T.graph := by
  rw [gram_actual_graph,mem_gramGraph]
  constructor
  · rintro ⟨y,hy,hz⟩
    have hi := (gram_pairing T hd hy hz hy hz).1
    rw [inner_zero_left] at hi
    have hy0 := inner_self_eq_zero.mp hi.symm
    simpa [hy0] using hy
  · intro hx
    exact ⟨0,hx,T.adjoint.graph.zero_mem⟩

theorem formal_graph_pair (A : H →ₗ.[ℂ] H) (h : A.IsFormalAdjoint A)
    {x y u v : H} (hx : (x,y) ∈ A.graph) (hu : (u,v) ∈ A.graph) :
    inner ℂ y u = inner ℂ x v := by
  obtain ⟨xx,he,hf⟩ := (LinearPMap.mem_graph_iff _).1 hx
  obtain ⟨uu,hg,hh⟩ := (LinearPMap.mem_graph_iff _).1 hu
  have hp := h xx uu
  rw [he,hf,hg,hh] at hp
  exact hp

/-- A positive integer power of the exact symmetric graph has zero
fiber precisely the same as the underlying symmetric operator. No
statement about the domain of arbitrary other vectors is inserted. -/
theorem power_graph_zero (A : H →ₗ.[ℂ] H) (h : A.IsFormalAdjoint A)
    (n : ℕ) (x : H) :
    powerGraph A (n+1) x 0 ↔ (x,0) ∈ A.graph := by
  induction n generalizing x with
  | zero => simp [powerGraph]
  | succ n ih =>
    change (∃ z, (x,z) ∈ A.graph ∧ powerGraph A (n+1) z 0) ↔ (x,0) ∈ A.graph
    constructor
    · rintro ⟨z,hz,hp⟩
      have hz0 := (ih z).mp hp
      have hh := formal_graph_pair A h hz hz0
      rw [inner_zero_right] at hh
      have hzero := inner_self_eq_zero.mp hh
      simpa [hzero] using hz
    · intro hx
      exact ⟨0,hx,(ih 0).mpr A.graph.zero_mem⟩

theorem local_signed_zero (T R : H →ₗ.[ℂ] H)
    (hdT : Dense (T.domain : Set H)) (hdR : Dense (R.domain : Set H))
    (hR : IsSelfAdjoint R)
    (h8 : ∀ x y, powerGraph R 8 x y ↔ (x,y) ∈ (gram T).graph)
    (x : H) : (x,0) ∈ R.graph ↔ (x,0) ∈ T.graph := by
  have hr : R.IsFormalAdjoint R := by
    have he := LinearPMap.adjoint_isFormalAdjoint hdR
    rw [LinearPMap.isSelfAdjoint_def.mp hR] at he
    exact he
  exact ((power_graph_zero R hr 7 x).symm.trans (h8 x 0)).trans (gram_graph_zero T hdT x)

/-- Stack-zero uses the actual finite PiLp Hilbert form factor and
its exact full common domain. -/
theorem stack_graph_zero (R : ι → H →ₗ.[ℂ] H) (x : H) :
    (x,0) ∈ (stack R).graph ↔ ∀ v, (x,0) ∈ (R v).graph := by
  constructor
  · intro hx v
    obtain ⟨a,ha,hz⟩ := (LinearPMap.mem_graph_iff _).1 hx
    let b : (R v).domain := ⟨a.val,(mem_commonDomain R a.val).1 a.property v⟩
    have hh := (R v).mem_graph b
    have hzv : R v b = 0 := by
      have he := congrArg (fun y => y v) hz
      exact he
    rw [hzv,show b.val=x from ha] at hh
    exact hh
  · intro h
    have hd : x ∈ (stack R).domain := (mem_commonDomain R x).2
      (fun v => LinearPMap.mem_domain_of_mem_graph (h v))
    let a : (stack R).domain := ⟨x,hd⟩
    have he : stack R a = 0 := by
      ext v
      change R v ⟨x,(mem_commonDomain R x).1 hd v⟩ = 0
      obtain ⟨b,hb,hz⟩ := (LinearPMap.mem_graph_iff _).1 (h v)
      have hbe : b=⟨x,(mem_commonDomain R x).1 hd v⟩ := Subtype.ext hb
      rwa [←hbe]
    rw [←he]
    exact (stack R).mem_graph a

/-- True physical zero sector equality for the specified original
positive realization. It entails neither separate Brown constituent
zero nor a normalizable nonzero atom in the full Hilbert space. -/
theorem joint_zero_actual (D : Submodule ℂ H) (T F R : ι → H →ₗ.[ℂ] H)
    (h : NativeWordCore D T F)
    (hR : ∀ v, IsSelfAdjoint (R v) ∧ Positive (R v) ∧
      ∀ x y : H, powerGraph (R v) 8 x y ↔ (x,y) ∈ (gram (T v).closure).graph)
    (hD : D ≤ (stack R).domain) (hd : Dense ((stack R).domain : Set H)) (x : H) :
    (x,0) ∈ (gram (stack R)).graph ↔ ∀ v, (x,0) ∈ (T v).closure.graph := by
  rw [gram_graph_zero _ hd,stack_graph_zero]
  apply forall_congr'
  intro v
  have hdT : Dense ((T v).closure.domain : Set H) := by
    apply h.dense.mono
    rw [←h.sourceDomain v]
    exact (T v).le_closure.1
  have hdR : Dense ((R v).domain : Set H) := by
    apply h.dense.mono
    intro y hy
    exact (mem_commonDomain R y).1 (hD hy) v
  exact local_signed_zero (T v).closure (R v) hdT hdR (hR v).1 (hR v).2.2 x

theorem original_zero_sector (roots : SpectralOcticRoot H)
    (D : Submodule ℂ H) (T F : ι → H →ₗ.[ℂ] H) (h : NativeWordCore D T F) :
    ∃ R : ι → H →ₗ.[ℂ] H, IsSelfAdjoint (gram (stack R)) ∧ Positive (gram (stack R)) ∧
      ∀ x : H, (x,0) ∈ (gram (stack R)).graph ↔ ∀ v, (x,0) ∈ (T v).closure.graph := by
  obtain ⟨R,hR,hD,_,hd,hSA,hpos⟩ := original_positive_Hamiltonian roots D T F h
  exact ⟨R,hSA,hpos,joint_zero_actual D T F R h hR hD hd⟩

#print axioms gram_graph_zero
#print axioms power_graph_zero
#print axioms stack_graph_zero
#print axioms joint_zero_actual
#print axioms original_zero_sector
end
end LQG.Canonical.HLLActualPhysicalZeroSector
