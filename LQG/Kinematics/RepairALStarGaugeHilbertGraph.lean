import LQG.Kinematics.RepairALStarGaugeSpectators

/-! Lift the actual finite magnetic covariance to the real unbounded
Haar volume graph. The original AL matrix columns are graph total; every
actual finite-graph gauge pullback preserves the entire closed volume
graph when all participating outgoing legs meet the same vertex.
Inactive tangents and all incoming target factors remain independent. -/
noncomputable section
namespace LQG.Kinematics.ALStarGauge
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Diagonal
open LQG.Geometry.ActualAL LQG.Geometry.ActualVolume
open scoped Matrix InnerProductSpace LinearPMap Topology
open Matrix Finset
variable {E : Type} [Fintype E] [LinearOrder E]

def channel (n : E → ℕ) (S R : M n) (t a : SpinBasis n) : Space E :=
  ∑ u : SpinBasis n, ∑ b : SpinBasis n, (S b a * R u t) • ALStarVolume.raw E n u b

def sourceMatrix {V : Type*} (Γ : Graph V E) (n : E → ℕ) (g : V → SU2) : M n :=
  (sourceRepFamily n (fun e => g (Γ.source e)))ᵀ

def targetMatrix {V : Type*} (Γ : Graph V E) (n : E → ℕ) (g : V → SU2) : M n :=
  (sourceRepFamily n (fun e => g (Γ.target e)))ᴴ

section HaarReindex
attribute [local instance] Classical.decEq

private def indexEquiv (n : E → ℕ) : SpinBasis n × SpinBasis n ≃ Indices n where
  toFun q := fun e => (q.2 e,q.1 e)
  invFun q := (fun e => (q e).2,fun e => (q e).1)
  left_inv q := by cases q; rfl
  right_inv q := by
    funext e
    change ((q e).1,(q e).2) = q e
    cases q e
    rfl

/-- Normalized Haar kernel action on both endpoints simultaneously. -/
theorem raw_gauge_channel {V : Type*} [Fintype V] (Γ : Graph V E)
    (n : E → ℕ) (g : V → SU2) (t a : SpinBasis n) :
    Γ.gaugeL2 g (ALStarVolume.raw E n t a) =
      channel n (sourceMatrix Γ n g) (targetMatrix Γ n g) t a := by
  rw [raw_gauge_action]
  unfold channel
  let F (q : Indices n) : Space E :=
    (sourceRepFamily n (fun e => g (Γ.source e)) a (fun e => (q e).1) *
       star (sourceRepFamily n (fun e => g (Γ.target e)) t (fun e => (q e).2))) •
         ALStarVolume.raw E n (fun e => (q e).2) (fun e => (q e).1)
  change ∑ q, F q = _
  rw [← Equiv.sum_comp (indexEquiv n) F,Fintype.sum_prod_type]
  apply Finset.sum_congr
  · ext u; simp
  · intro u _
    apply Finset.sum_congr
    · ext b; simp
    · intro b _; rfl
end HaarReindex

def volumeColumn (κ : ℝ) (T : E → LQG.Geometry.FluxTetrahedron.V)
    (n : E → ℕ) (t a : SpinBasis n) : Space E :=
  ∑ b : SpinBasis n, Vop κ n T b a • ALStarVolume.raw E n t b

/-- Actual V acts on the source factor of a normalized Haar channel. -/
theorem volume_channel_graph (κ : ℝ) (T : E → LQG.Geometry.FluxTetrahedron.V)
    (n : E → ℕ) (S R : M n) (t a : SpinBasis n) :
    (channel n S R t a,channel n (Vop κ n T*S) R t a) ∈
      (ALStarVolume.volumeOp E T κ).graph := by
  let r := ALStarVolume.raw E n
  let W := Vop κ n T
  let F (u b : SpinBasis n) : Space E × Space E :=
    ((S b a*R u t) • r u b,(S b a*R u t) • volumeColumn κ T n u b)
  have hs : (∑ u : SpinBasis n, ∑ b : SpinBasis n, F u b) ∈
      (ALStarVolume.volumeOp E T κ).graph := by
    apply Submodule.sum_mem
    intro u _
    apply Submodule.sum_mem
    intro b _
    exact (ALStarVolume.volumeOp E T κ).graph.smul_mem (S b a*R u t)
      (ALStarVolume.volume_raw_graph E T κ n u b)
  have he : (∑ u : SpinBasis n, ∑ b : SpinBasis n, F u b) =
      (channel n S R t a,channel n (W*S) R t a) := by
    apply Prod.ext
    · simp only [Prod.fst_sum,F,channel,r]
    · simp only [Prod.snd_sum,F,channel]
      apply Finset.sum_congr rfl
      intro u _
      change (∑ b : SpinBasis n, (S b a*R u t) • (∑ c, W c b • r u c)) =
        ∑ c : SpinBasis n, ((W*S) c a*R u t) • r u c
      simp only [Finset.smul_sum,smul_smul]
      calc
        (∑ b : SpinBasis n, ∑ c : SpinBasis n, (S b a*R u t*W c b) • r u c) =
          ∑ c : SpinBasis n, ∑ b : SpinBasis n, (S b a*R u t*W c b) • r u c := Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro c _
          rw [← Finset.sum_smul]
          congr 1
          rw [Matrix.mul_apply,Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro b _
          ring
  rw [he] at hs
  exact hs

private theorem channel_source_comp (n : E → ℕ) (S R W : M n) (t a : SpinBasis n) :
    (∑ b : SpinBasis n, W b a • channel n S R t b) = channel n (S*W) R t a := by
  let r := ALStarVolume.raw E n
  change ∑ b : SpinBasis n, W b a • (∑ u : SpinBasis n, ∑ c : SpinBasis n,
    (S c b*R u t) • r u c) = ∑ u : SpinBasis n, ∑ c : SpinBasis n,
      ((S*W) c a*R u t) • r u c
  simp only [Finset.smul_sum,smul_smul]
  calc
    (∑ b : SpinBasis n, ∑ u : SpinBasis n, ∑ c : SpinBasis n,
        (W b a*(S c b*R u t)) • r u c) =
      ∑ u : SpinBasis n, ∑ b : SpinBasis n, ∑ c : SpinBasis n,
        (W b a*(S c b*R u t)) • r u c := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      calc
        (∑ b : SpinBasis n, ∑ c : SpinBasis n, (W b a*(S c b*R u t)) • r u c) =
          ∑ c : SpinBasis n, ∑ b : SpinBasis n, (W b a*(S c b*R u t)) • r u c := Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro c _
          rw [← Finset.sum_smul]
          congr 1
          rw [Matrix.mul_apply,Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro b _
          ring

/-- Genuine finite-graph gauge pullback transports every original raw
magnetic volume graph pair. No volume-column covariance input. -/
theorem raw_graph_gauge {V : Type*} [Fintype V] (Γ : Graph V E)
    (κ : ℝ) (T : E → LQG.Geometry.FluxTetrahedron.V) (v : V)
    (h : ∀ e, T e ≠ 0 → Γ.source e = v)
    (n : E → ℕ) (g : V → SU2) (t a : SpinBasis n) :
    (Γ.gaugeL2 g (ALStarVolume.raw E n t a),Γ.gaugeL2 g (volumeColumn κ T n t a)) ∈
      (ALStarVolume.volumeOp E T κ).graph := by
  let S := sourceMatrix Γ n g
  let R := targetMatrix Γ n g
  have hm : Commute S (Vop κ n T) := sourceFamilyTranspose_commutes_volume κ n T
    (fun e => g (Γ.source e)) (g v) (fun e he => congrArg g (h e he))
  have hout : Γ.gaugeL2 g (volumeColumn κ T n t a) =
      channel n (S*Vop κ n T) R t a := by
    unfold volumeColumn
    rw [map_sum]
    simp only [map_smul,raw_gauge_channel]
    exact channel_source_comp n S R (Vop κ n T) t a
  rw [raw_gauge_channel,hout,hm.eq]
  exact volume_channel_graph κ T n S R t a

/-- Span of actual original unrotated magnetic graph columns. -/
def rawGraph (κ : ℝ) (T : E → LQG.Geometry.FluxTetrahedron.V) :
    Submodule ℂ (Space E × Space E) :=
  Submodule.span ℂ (Set.range (fun s : ALStarVolume.Index E =>
    (ALStarVolume.raw E s.1 s.2.1 s.2.2,volumeColumn κ T s.1 s.2.1 s.2.2)))

private theorem rawGraph_le (κ : ℝ) (T : E → LQG.Geometry.FluxTetrahedron.V) :
    rawGraph κ T ≤ (ALStarVolume.volumeOp E T κ).graph := by
  apply Submodule.span_le.mpr
  rintro _ ⟨s,rfl⟩
  exact ALStarVolume.volume_raw_graph E T κ s.1 s.2.1 s.2.2

private theorem eigenpair_rawGraph (κ : ℝ) (T : E → LQG.Geometry.FluxTetrahedron.V)
    (s : ALStarVolume.Index E) :
    (ALStarVolume.volumeBasis E T s,(ALStarVolume.weights E T κ s : ℂ) •
      ALStarVolume.volumeBasis E T s) ∈ rawGraph κ T := by
  let f (b : SpinBasis s.1) : Space E × Space E :=
    (ALStarVolume.U E T s.1 b s.2.2) •
      (ALStarVolume.raw E s.1 s.2.1 b,volumeColumn κ T s.1 s.2.1 b)
  have hr : (∑ b : SpinBasis s.1, f b) ∈ rawGraph κ T := by
    apply Submodule.sum_mem
    intro b _
    exact (rawGraph κ T).smul_mem _ (Submodule.subset_span ⟨⟨s.1,s.2.1,b⟩,rfl⟩)
  have hf : (∑ b : SpinBasis s.1, f b).1 = ALStarVolume.volumeBasis E T s := by
    simp only [Prod.fst_sum,f,Prod.smul_mk,ALStarVolume.volumeBasis_apply,ALStarVolume.eigenState]
  have hp := rawGraph_le κ T hr
  have heig := (ALStarVolume.volumeOp E T κ).mem_graph
    ⟨ALStarVolume.volumeBasis E T s,mode_mem _ _ s⟩
  rw [show ALStarVolume.volumeOp E T κ
    ⟨ALStarVolume.volumeBasis E T s,mode_mem _ _ s⟩ =
      (ALStarVolume.weights E T κ s : ℂ) • ALStarVolume.volumeBasis E T s from mode_eval _ _ s] at heig
  have h₂ : (∑ b : SpinBasis s.1, f b).2 = (ALStarVolume.weights E T κ s : ℂ) •
      ALStarVolume.volumeBasis E T s := by
    exact (ALStarVolume.volumeOp E T κ).mem_graph_snd_inj' hp heig hf
  have hh : (∑ b : SpinBasis s.1, f b) =
      (ALStarVolume.volumeBasis E T s,(ALStarVolume.weights E T κ s : ℂ) • ALStarVolume.volumeBasis E T s) :=
    Prod.ext hf h₂
  rwa [hh] at hr

/-- Actual original unrotated matrix graph is a core for the maximal
unbounded self-adjoint volume: no arbitrary magnetic domain assumed. -/
theorem rawGraph_closure (κ : ℝ) (T : E → LQG.Geometry.FluxTetrahedron.V) :
    (rawGraph κ T).topologicalClosure = (ALStarVolume.volumeOp E T κ).graph := by
  apply le_antisymm ((rawGraph κ T).topologicalClosure_minimal (rawGraph_le κ T)
    (ALStarVolume.volume_selfadjoint E T κ).isClosed)
  let b := ALStarVolume.volumeBasis E T
  let W := ALStarVolume.weights E T κ
  let A := ALStarVolume.volumeOp E T κ
  rintro z hz
  obtain ⟨x,rfl⟩ := A.mem_graph_iff'.mp hz
  have both := (b.hasSum_repr (x:Space E)).prodMk (b.hasSum_repr (A x))
  apply mem_closure_of_tendsto both (Filter.Eventually.of_forall ?_)
  intro I
  apply Submodule.sum_mem
  intro i _
  have hh := (rawGraph κ T).smul_mem (b.repr (x:Space E) i) (eigenpair_rawGraph κ T i)
  change (b.repr (x:Space E) i • b i,b.repr (A x) i • b i) ∈ _
  have heq : b.repr (A x) i = (W i : ℂ)*b.repr (x:Space E) i := by
    change b.repr (op b W x) i = (W i : ℂ)*b.repr (x:Space E) i
    simpa only [b.repr_apply_apply] using coefficients b W x i
  simpa only [Prod.smul_mk,smul_smul,heq,mul_comm (b.repr (x:Space E) i)] using hh

/-- Full unbounded original Hilbert graph covariance. In particular the
whole domain is transported, not only individual magnetic matrix entries. -/
theorem volume_graph_gauge {V : Type*} [Fintype V] (Γ : Graph V E)
    (κ : ℝ) (T : E → LQG.Geometry.FluxTetrahedron.V) (v : V)
    (h : ∀ e, T e ≠ 0 → Γ.source e = v)
    (g : V → SU2) (x y : Space E) (hxy : (x,y) ∈ (ALStarVolume.volumeOp E T κ).graph) :
    (Γ.gaugeL2 g x,Γ.gaugeL2 g y) ∈ (ALStarVolume.volumeOp E T κ).graph := by
  let U := Γ.gaugeL2 g
  let S : Submodule ℂ (Space E × Space E) :=
    (ALStarVolume.volumeOp E T κ).graph.comap (U.toLinearMap.prodMap U.toLinearMap)
  have hc : IsClosed (S : Set (Space E × Space E)) :=
    (ALStarVolume.volume_selfadjoint E T κ).isClosed.preimage
      ((U.continuous.comp continuous_fst).prodMk (U.continuous.comp continuous_snd))
  have hm : rawGraph κ T ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩
    exact raw_graph_gauge Γ κ T v h s.1 g s.2.1 s.2.2
  have hh : (ALStarVolume.volumeOp E T κ).graph ≤ S := by
    rw [← rawGraph_closure κ T]
    exact (rawGraph κ T).topologicalClosure_minimal hm hc
  exact hh hxy

#print axioms raw_gauge_channel
#print axioms raw_graph_gauge
#print axioms rawGraph_closure
#print axioms volume_graph_gauge
end LQG.Kinematics.ALStarGauge
