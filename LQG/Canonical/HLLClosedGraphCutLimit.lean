import LQG.Canonical.HLLActualSpinCutProjection
import LQG.Canonical.ReducedDustGramOperator

/-! Direct closed-graph form-minimizer proof of the local strong
resolvent limit from the original HLL physical-root approximation
note. This uses orthogonal projections onto increasing finite
rectangular graph sections instead of extracting a weak subsequence. -/
namespace LQG.Canonical.HLLClosedGraphCutLimit
open Set Filter WithLp
open scoped InnerProductSpace Topology
open LQG.Canonical.HLLActualSpinCutProjection
open LQG.Canonical.ReducedDustSpinCore LQG.Canonical.HLLNativeFiniteWords
open LQG.Canonical.ReducedDustHilbertOperators
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {I : Type*} (b : HilbertBasis I ℂ H) (cap : I → ℕ)
variable (hf : ∀ J,{i | cap i≤J}.Finite)

/-- Orthogonal projections onto increasing complete subspaces with
dense union in a closed subspace converge strongly to its actual
orthogonal projection. -/
theorem increasing_graph_projection {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (G : Submodule ℂ K) [G.HasOrthogonalProjection]
    (F : ℕ → Submodule ℂ K) [∀ J, (F J).HasOrthogonalProjection]
    (hle : ∀ J,F J≤G) (hm : ∀ {J L}, J≤L → F J≤F L)
    (hd : ∀ z ∈ G, ∀ ε>0, ∃ J, ∃ y ∈ F J, ‖z-y‖<ε) (x : K) :
    Tendsto (fun J : ℕ => (F J).starProjection x) atTop (𝓝 (G.starProjection x)) := by
  let p := G.starProjection x
  have hp : p∈G := (G.orthogonalProjectionOnto x).property
  have he (J : ℕ) : (F J).starProjection x = (F J).starProjection p := by
    exact congrArg Subtype.val (Submodule.orthogonalProjectionOnto_starProjection_of_le (hle J) x).symm
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨J,y,hy,hy'⟩ := hd p hp (ε/2) (half_pos hε)
  filter_upwards [eventually_ge_atTop J] with L hL
  rw [dist_eq_norm,he]
  have hfix : (F L).starProjection y=y :=
    (F L).starProjection_eq_self_iff.mpr (hm hL hy)
  have ha : (F L).starProjection p-p = (F L).starProjection (p-y)+(y-p) := by
    rw [map_sub,hfix]; abel
  rw [ha]
  calc
    _ ≤ ‖(F L).starProjection (p-y)‖+‖y-p‖ := norm_add_le _ _
    _ ≤ ‖p-y‖+‖y-p‖ := add_le_add ((F L).norm_starProjection_apply_le _) le_rfl
    _ = ‖p-y‖+‖p-y‖ := by rw [norm_sub_rev y p]
    _ < ε := by linarith

/-- Actual signed finite-spin word as the densely defined partial
linear map, with its genuine minimal closure. -/
def T0 (W : Word b) : H →ₗ.[ℂ] H :=
  spinWord b (fun i => W.forward (spinBasis b i))

theorem T0_graph (W : Word b) (x : spinCore b) :
    (x.val,(W.forward x : H)) ∈ (T0 b W).graph := by
  have h := (T0 b W).mem_graph x
  have he : T0 b W x = (W.forward x : H) := (word_reconstruction W x).1
  rwa [he] at h

theorem T0_closable (W : Word b) : (T0 b W).IsClosable := by
  let F := spinWord b (fun i => W.backward (spinBasis b i))
  apply closable_of_dense_formalAdjoint (T0 b W) F (spinCore_dense b)
  intro x y
  have hx : T0 b W x = (W.forward x : H) := (word_reconstruction W x).1
  have hy : F y = (W.backward y : H) := (word_reconstruction W y).2
  rw [hx,hy]
  exact W.pairing x y

def L2Graph (T : H →ₗ.[ℂ] H) : Submodule ℂ (WithLp 2 (H×H)) :=
  T.graph.map (WithLp.linearEquiv 2 ℂ (H×H)).symm.toLinearMap

theorem mem_L2Graph (T : H →ₗ.[ℂ] H) (p : WithLp 2 (H×H)) :
    p∈L2Graph T ↔ ofLp p ∈ T.graph := by
  constructor
  · rintro ⟨q,hq,hqp⟩
    have h := congrArg (ofLp : WithLp 2 (H×H) → H×H) hqp
    exact h ▸ hq
  · intro h
    exact ⟨ofLp p,h,by rfl⟩

theorem L2Graph_closed (T : H →ₗ.[ℂ] H) (ht : T.IsClosed) :
    IsClosed (L2Graph T : Set (WithLp 2 (H×H))) := by
  have h : (L2Graph T : Set (WithLp 2 (H×H))) =
      ofLp ⁻¹' (T.graph : Set (H×H)) := by ext p; exact mem_L2Graph T p
  rw [h]
  exact ht.preimage (WithLp.prod_continuous_ofLp _ _ _)

def cutInclusion (J : ℕ) : cut b cap J →ₗ[ℂ] spinCore b :=
  (cut b cap J).subtype.codRestrict _ (fun x => cut_le_core b cap J x.property)

def graphCutMap (W : Word b) (J : ℕ) : cut b cap J →ₗ[ℂ] WithLp 2 (H×H) :=
  (WithLp.linearEquiv 2 ℂ (H×H)).symm.toLinearMap.comp
    ((cut b cap J).subtype.prod ((spinCore b).subtype.comp (W.forward.comp (cutInclusion b cap J))))

def Gcut (W : Word b) (J : ℕ) : Submodule ℂ (WithLp 2 (H×H)) :=
  LinearMap.range (graphCutMap b cap W J)

include hf in
theorem GcutFinite (W : Word b) (J : ℕ) : FiniteDimensional ℂ (Gcut b cap W J) := by
  letI := cutFinDim b cap hf J
  unfold Gcut
  infer_instance

theorem Gcut_mem_pair (W : Word b) (J : ℕ) (x : cut b cap J) :
    toLp 2 (x.val,(W.forward (cutInclusion b cap J x) : H)) ∈ Gcut b cap W J :=
  ⟨x,rfl⟩

theorem Gcut_le (W : Word b) (J : ℕ) : Gcut b cap W J ≤ L2Graph (T0 b W).closure := by
  rintro p ⟨x,rfl⟩
  apply (mem_L2Graph _ _).2
  exact LinearPMap.le_graph_of_le (T0 b W).le_closure (T0_graph b W (cutInclusion b cap J x))

theorem Gcut_mono (W : Word b) {J K : ℕ} (h : J≤K) : Gcut b cap W J ≤ Gcut b cap W K := by
  rintro p ⟨x,rfl⟩
  let y : cut b cap K := ⟨x.val,cut_mono b cap h x.property⟩
  exact ⟨y,rfl⟩

/-- Every original finite spin graph pair already belongs to a
genuine finite rectangular graph section. -/
theorem T0_pair_in_some_cut (W : Word b) (p : H×H) (hp : p∈(T0 b W).graph) :
    ∃ J, toLp 2 p ∈ Gcut b cap W J := by
  obtain ⟨x,hx,hy⟩ := (LinearPMap.mem_graph_iff _).1 hp
  obtain ⟨J,hJ⟩ := core_cut_exhaustion b cap x.val x.property
  let y : cut b cap J := ⟨x.val,hJ⟩
  have hz : cutInclusion b cap J y=x := rfl
  refine ⟨J,y,?_⟩
  change toLp 2 (y.val,(W.forward (cutInclusion b cap J y) : H)) = toLp 2 p
  have hxy : (W.forward x : H)=p.2 := ((word_reconstruction W x).1.symm.trans hy)
  rw [hz,hx,hxy]

/-- The graph sections are dense in the genuine minimal closed signed
graph, by closability and the definition of graph closure. -/
theorem Gcut_dense (W : Word b) (z : WithLp 2 (H×H)) (hz : z∈L2Graph (T0 b W).closure)
    (ε : ℝ) (hε : 0<ε) :
    ∃ J, ∃ y ∈ Gcut b cap W J, ‖z-y‖<ε := by
  have hcl : ofLp z∈closure ((T0 b W).graph : Set (H×H)) := by
    have hh := (mem_L2Graph _ _).1 hz
    rw [←(T0_closable b W).graph_closure_eq_closure_graph] at hh
    exact hh
  have hh : z∈closure (toLp 2 '' ((T0 b W).graph : Set (H×H))) := by
    have hc : ContinuousAt (toLp 2 : H×H → WithLp 2 (H×H)) (ofLp z) := (WithLp.prod_continuous_toLp 2 H H).continuousAt
    have h := mem_closure_image hc hcl
    exact h
  obtain ⟨y,⟨q,hq,rfl⟩,hy⟩ := Metric.mem_closure_iff.mp hh ε hε
  obtain ⟨J,hJ⟩ := T0_pair_in_some_cut b cap W q hq
  exact ⟨J,toLp 2 q,hJ,by simpa [dist_eq_norm] using hy⟩

/-- Strong convergence of the actual finite graph form minimizers.
This is the local approximation theorem in graph form, before the
explicit (I+R_J*R_J)^-1 resolvent first-coordinate comparison. -/
theorem Gcut_projection_strong (W : Word b) (x : WithLp 2 (H×H)) :
    letI : CompleteSpace (L2Graph (T0 b W).closure) :=
      (L2Graph_closed _ (T0_closable b W).closure_isClosed).completeSpace_coe
    let G := L2Graph (T0 b W).closure
    letI : ∀ J, CompleteSpace (Gcut b cap W J) := fun J => by
      letI := GcutFinite b cap hf W J
      infer_instance
    Tendsto (fun J : ℕ => (Gcut b cap W J).starProjection x) atTop (𝓝 (G.starProjection x)) := by
  dsimp only
  letI : CompleteSpace (L2Graph (T0 b W).closure) :=
    (L2Graph_closed _ (T0_closable b W).closure_isClosed).completeSpace_coe
  letI : ∀ J, CompleteSpace (Gcut b cap W J) := fun J => by
    letI := GcutFinite b cap hf W J
    infer_instance
  exact increasing_graph_projection (L2Graph (T0 b W).closure) (Gcut b cap W) (Gcut_le b cap W)
    (fun h => Gcut_mono b cap W h) (Gcut_dense b cap W) x

#print axioms Gcut_dense
#print axioms Gcut_projection_strong
end
end LQG.Canonical.HLLClosedGraphCutLimit
