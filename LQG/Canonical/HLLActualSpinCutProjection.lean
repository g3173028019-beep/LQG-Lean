import LQG.Canonical.HLLActualGaussSpinCore
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! The true finite-spin projections for the existing HLL rectangular
approximation note. Each maximum-spin cutoff has finite dimension,
their union is the genuine normalized spin core, and the actual
orthogonal projections converge strongly to identity. No claim of
graph-norm convergence of P_J on arbitrary closed-domain vectors. -/
namespace LQG.Canonical.HLLActualSpinCutProjection
open Set Filter
open scoped InnerProductSpace Topology
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Graph.Spin.Block LQG.Kinematics.Graph.Spin.PW
open LQG.Canonical.ReducedDustSpinCore LQG.Canonical.HLLNativeFiniteWords
noncomputable section
attribute [local instance] Classical.decEq
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {I : Type*} (b : HilbertBasis I ℂ H) (cap : I → ℕ)

def cut (J : ℕ) : Submodule ℂ H := Submodule.span ℂ (b '' {i | cap i≤J})

theorem cut_le_core (J : ℕ) : cut b cap J ≤ spinCore b := by
  apply Submodule.span_mono
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨i,rfl⟩

theorem cut_mono {J K : ℕ} (h : J≤K) : cut b cap J ≤ cut b cap K := by
  apply Submodule.span_mono
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨i,hi.trans h,rfl⟩

theorem core_cut_exhaustion (x : H) (hx : x ∈ spinCore b) :
    ∃ J, x ∈ cut b cap J := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i,rfl⟩ := h
    exact ⟨cap i, Submodule.subset_span ⟨i,by change cap i≤cap i; exact le_rfl,rfl⟩⟩
  | zero => exact ⟨0,Submodule.zero_mem _⟩
  | add x y _ _ h₁ h₂ =>
    obtain ⟨J,hJ⟩ := h₁
    obtain ⟨K,hK⟩ := h₂
    exact ⟨max J K, Submodule.add_mem _ (cut_mono b cap (le_max_left _ _) hJ)
      (cut_mono b cap (le_max_right _ _) hK)⟩
  | smul c x _ h =>
    obtain ⟨J,hJ⟩ := h
    exact ⟨J,Submodule.smul_mem _ _ hJ⟩

variable (hc : ∀ J, {i | cap i≤J}.Finite)
include hc in
theorem cutFinDim (J : ℕ) : FiniteDimensional ℂ (cut b cap J) :=
  FiniteDimensional.span_of_finite ℂ ((hc J).image b)

/-- The actual orthogonal finite-spin cap projection on the entire
Hilbert space, with codomain the finite spectral spin span. -/
def cutOnto (J : ℕ) : H →L[ℂ] cut b cap J :=
  letI := cutFinDim b cap hc J
  (cut b cap J).orthogonalProjectionOnto

def cutP (J : ℕ) : H →L[ℂ] H :=
  letI := cutFinDim b cap hc J
  (cut b cap J).starProjection

theorem cutP_mem (J : ℕ) (x : H) : cutP b cap hc J x ∈ cut b cap J :=
  (cutOnto b cap hc J x).property

theorem cutP_fix (J : ℕ) {x : H} (hx : x ∈ cut b cap J) : cutP b cap hc J x=x := by
  letI := cutFinDim b cap hc J
  exact (cut b cap J).starProjection_eq_self_iff.mpr hx

theorem cutP_norm (J : ℕ) (x : H) : ‖cutP b cap hc J x‖≤‖x‖ := by
  letI := cutFinDim b cap hc J
  exact (cut b cap J).norm_starProjection_apply_le x

theorem cutP_eventual_core (x : spinCore b) :
    ∀ᶠ J : ℕ in atTop, cutP b cap hc J x.val=x.val := by
  obtain ⟨K,hK⟩ := core_cut_exhaustion b cap x.val x.property
  filter_upwards [eventually_ge_atTop K] with J hJ
  exact cutP_fix b cap hc J (cut_mono b cap hJ hK)

/-- Strong convergence on every actual Hilbert vector, not restricted
to finite spin states. This uses the true orthogonal contractions. -/
theorem cutP_strong (x : H) : Tendsto (fun J : ℕ => cutP b cap hc J x) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨y,hy,hxy⟩ := (spinCore_dense b).exists_dist_lt x (half_pos hε)
  have hnorm : ‖x-y‖<ε/2 := by simpa [dist_comm,dist_eq_norm] using hxy
  filter_upwards [cutP_eventual_core b cap hc ⟨y,hy⟩] with J hJ
  change cutP b cap hc J y=y at hJ
  rw [dist_eq_norm]
  have he : cutP b cap hc J x-x = cutP b cap hc J (x-y)+(y-x) := by
    rw [map_sub,hJ]
    abel
  rw [he]
  calc
    _ ≤ ‖cutP b cap hc J (x-y)‖+‖y-x‖ := norm_add_le _ _
    _ ≤ ‖x-y‖+‖y-x‖ := add_le_add (cutP_norm b cap hc J (x-y)) le_rfl
    _ = ‖x-y‖+‖x-y‖ := by rw [norm_sub_rev y x]
    _ < ε := by linarith

/- The actual normalized Gauss cap fibers are finite, including all
intertwiner multiplicities. No abstract finite cutoff hypothesis. -/
variable {V E : Type*} [Fintype V] [Fintype E] (Γ : Graph V E)

def gaussCap (i : Index Γ) : ℕ := Finset.univ.sup i.1

theorem gaussCap_finite (J : ℕ) : {i : Index Γ | gaussCap Γ i≤J}.Finite := by
  let B := {n : E → ℕ // ∀ e, n e≤J}
  let f : B → (E → Fin (J+1)) := fun n e => ⟨n.val e,by have := n.property e; omega⟩
  letI : Finite B := Finite.of_injective f (by
    intro n m he
    apply Subtype.ext
    funext e
    exact congrArg Fin.val (congrFun he e))
  let C := (n : B) × Multiplet Γ n.val
  letI : Finite C := inferInstance
  let g : {i : Index Γ // gaussCap Γ i≤J} → C :=
    fun i => ⟨⟨i.val.1,fun e => (Finset.le_sup (f:=i.val.1) (Finset.mem_univ e)).trans i.property⟩,i.val.2⟩
  let forget : C → Index Γ := fun q => ⟨q.1.val,q.2⟩
  letI : Finite {i : Index Γ // gaussCap Γ i≤J} := Finite.of_injective g (by
    intro x y h
    apply Subtype.ext
    exact congrArg forget h)
  exact Set.toFinite _

def gaussSpinProjection (J : ℕ) : Γ.gaussSpace →L[ℂ] Γ.gaussSpace :=
  cutP (gaussBasis Γ) (gaussCap Γ) (gaussCap_finite Γ) J

theorem gaussSpinProjection_strong (x : Γ.gaussSpace) :
    Tendsto (fun J : ℕ => gaussSpinProjection Γ J x) atTop (𝓝 x) :=
  cutP_strong (gaussBasis Γ) (gaussCap Γ) (gaussCap_finite Γ) x

#print axioms cutP_strong
#print axioms gaussCap_finite
#print axioms gaussSpinProjection_strong
end
end LQG.Canonical.HLLActualSpinCutProjection
