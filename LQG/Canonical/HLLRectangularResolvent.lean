import LQG.Canonical.HLLClosedGraphCutLimit
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Exact original rectangular Gram finite-spin resolvent convergence,
the local part of canonical-dust-physical-root-approximation.md.
The finite section is T_0 P_J, not P_J T_0 P_J. Its actual graph
form minimizer gives the resolvent directly at -1. -/
namespace LQG.Canonical.HLLRectangularResolvent
open Set Filter WithLp
open scoped InnerProductSpace Topology
open LQG.Canonical.HLLActualSpinCutProjection LQG.Canonical.HLLClosedGraphCutLimit
open LQG.Canonical.ReducedDustSpinCore LQG.Canonical.HLLNativeFiniteWords
open LQG.Canonical.ReducedDustHilbertOperators LQG.Canonical.ReducedDustGramOperator
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {I : Type*} (b : HilbertBasis I ℂ H) (cap : I → ℕ)
variable (hf : ∀ J,{i | cap i≤J}.Finite)

def rect (W : Word b) (J : ℕ) : H →L[ℂ] H :=
  letI := cutFinDim b cap hf J
  (LinearMap.toContinuousLinearMap
    ((spinCore b).subtype.comp (W.forward.comp (cutInclusion b cap J)))).comp (cutOnto b cap hf J)

theorem rect_value (W : Word b) (J : ℕ) (x : H) :
    rect b cap hf W J x =
      (W.forward ⟨cutP b cap hf J x,cut_le_core b cap J (cutP_mem b cap hf J x)⟩ : H) := rfl

/-- Exact finite rank rectangular operator contains the full output of
the original finite signed primitive graph. -/
theorem rect_true_graph (W : Word b) (J : ℕ) (x : H) :
    (cutP b cap hf J x,rect b cap hf W J x) ∈ (T0 b W).graph := by
  rw [rect_value]
  exact T0_graph b W ⟨cutP b cap hf J x,cut_le_core b cap J (cutP_mem b cap hf J x)⟩

def finiteGram (W : Word b) (J : ℕ) : H →L[ℂ] H :=
  (rect b cap hf W J).adjoint.comp (rect b cap hf W J)

theorem finiteGram_pair (W : Word b) (J : ℕ) (x : H) :
    inner ℂ x (finiteGram b cap hf W J x) =
      inner ℂ (rect b cap hf W J x) (rect b cap hf W J x) :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

def finiteGraphProjection (W : Word b) (J : ℕ) (f : H) : WithLp 2 (H×H) :=
  letI := GcutFinite b cap hf W J
  (Gcut b cap W J).starProjection (toLp 2 (f,0))

def closedGraphProjection (W : Word b) (f : H) : WithLp 2 (H×H) :=
  letI := (L2Graph_closed _ (T0_closable b W).closure_isClosed).completeSpace_coe
  (L2Graph (T0 b W).closure).starProjection (toLp 2 (f,0))

theorem finiteGraphProjection_mem (W : Word b) (J : ℕ) (f : H) :
    finiteGraphProjection b cap hf W J f∈Gcut b cap W J := by
  letI := GcutFinite b cap hf W J
  exact ((Gcut b cap W J).orthogonalProjectionOnto (toLp 2 (f,0))).property

theorem finiteGraphProjection_orth (W : Word b) (J : ℕ) (f : H) :
    toLp 2 (f,0)-finiteGraphProjection b cap hf W J f∈(Gcut b cap W J)ᗮ := by
  letI := GcutFinite b cap hf W J
  exact (Gcut b cap W J).sub_starProjection_mem_orthogonal _

def resolventJ (W : Word b) (J : ℕ) (f : H) : H :=
  (ofLp (finiteGraphProjection b cap hf W J f)).1 + f - cutP b cap hf J f

def resolventLimit (W : Word b) (f : H) : H :=
  (ofLp (closedGraphProjection b W f)).1

theorem cutP_pair (J : ℕ) (x y : H) :
    inner ℂ (cutP b cap hf J x) y = inner ℂ x (cutP b cap hf J y) := by
  letI := cutFinDim b cap hf J
  exact (cut b cap J).inner_starProjection_left_eq_right x y

/-- This is the exact finite resolvent equation for the actual full
rectangular Gram. The complement to D_J is the unchanged (I-P_J)f,
not confused with a physical zero mode. -/
theorem finite_resolvent_equation (W : Word b) (J : ℕ) (f : H) :
    resolventJ b cap hf W J f + finiteGram b cap hf W J (resolventJ b cap hf W J f)=f := by
  let p := finiteGraphProjection b cap hf W J f
  let a := (ofLp p).1
  let y := (ofLp p).2
  let u := resolventJ b cap hf W J f
  obtain ⟨s,hs⟩ := finiteGraphProjection_mem b cap hf W J f
  have hs₁ : s.val=a := congrArg (fun z : WithLp 2 (H×H) => (ofLp z).1) hs
  have hs₂ : (W.forward (cutInclusion b cap J s) : H)=y :=
    congrArg (fun z : WithLp 2 (H×H) => (ofLp z).2) hs
  have ha : a ∈ cut b cap J := hs₁ ▸ s.property
  have hPu : cutP b cap hf J u=a := by
    change cutP b cap hf J (a+f-cutP b cap hf J f)=a
    rw [map_sub,map_add,cutP_fix b cap hf J ha,cutP_fix b cap hf J (cutP_mem b cap hf J f)]
    abel
  have hRu : rect b cap hf W J u=y := by
    rw [rect_value]
    have he : (⟨cutP b cap hf J u,cut_le_core b cap J (cutP_mem b cap hf J u)⟩ : spinCore b) =
        cutInclusion b cap J s := Subtype.ext (hPu.trans hs₁.symm)
    rw [he,hs₂]
  have horth := finiteGraphProjection_orth b cap hf W J f
  have test (z : H) : inner ℂ (cutP b cap hf J z) f =
      inner ℂ (cutP b cap hf J z) a + inner ℂ (rect b cap hf W J z) y := by
    let sz := cutOnto b cap hf J z
    have hm : toLp 2 (cutP b cap hf J z,rect b cap hf W J z) ∈ Gcut b cap W J :=
      ⟨sz,rfl⟩
    have hi := (Submodule.mem_orthogonal _ _).1 horth _ hm
    change inner ℂ (toLp 2 (cutP b cap hf J z,rect b cap hf W J z))
      (toLp 2 (f,0)-p) = 0 at hi
    rw [inner_sub_right,WithLp.prod_inner_apply,WithLp.prod_inner_apply] at hi
    change inner ℂ (cutP b cap hf J z) f + inner ℂ (rect b cap hf W J z) 0 -
      (inner ℂ (cutP b cap hf J z) a + inner ℂ (rect b cap hf W J z) y) = 0 at hi
    rwa [inner_zero_right,add_zero,sub_eq_zero] at hi
  have ht (z : H) : inner ℂ z (u+finiteGram b cap hf W J u) = inner ℂ z f := by
    have h := test z
    rw [cutP_pair,cutP_pair,cutP_fix b cap hf J ha] at h
    change inner ℂ z (a+f-cutP b cap hf J f +
      (rect b cap hf W J).adjoint (rect b cap hf W J u)) = _
    rw [hRu,inner_add_right,inner_sub_right,inner_add_right,
      ContinuousLinearMap.adjoint_inner_right,h]
    abel
  change u+finiteGram b cap hf W J u=f
  apply sub_eq_zero.mp
  have hi : inner ℂ (u+finiteGram b cap hf W J u-f) (u+finiteGram b cap hf W J u-f)=0 := by
    rw [inner_sub_right,ht,sub_self]
  exact inner_self_eq_zero.mp hi

theorem closed_resolvent_equation (W : Word b) (f : H) :
    (resolventLimit b W f,f-resolventLimit b W f) ∈ (gram (T0 b W).closure).graph := by
  let T := (T0 b W).closure
  let G := L2Graph T
  letI : CompleteSpace G := (L2Graph_closed _ (T0_closable b W).closure_isClosed).completeSpace_coe
  let p := closedGraphProjection b W f
  let a := (ofLp p).1
  let y := (ofLp p).2
  have hp : p∈G := (G.orthogonalProjectionOnto (toLp 2 (f,0))).property
  have hg : (a,y)∈T.graph := (mem_L2Graph T p).1 hp
  have horth : toLp 2 (f,0)-p∈Gᗮ := G.sub_starProjection_mem_orthogonal _
  have hd : Dense (T.domain : Set H) :=
    (spinCore_dense b).mono (T0 b W).le_closure.1
  have hAdj : (y,f-a)∈T.adjoint.graph := by
    rw [LinearPMap.adjoint_graph_eq_graph_adjoint hd]
    apply (Submodule.mem_adjoint_iff _ _).2
    intro c d hcd
    have hm : toLp 2 (c,d)∈G := (mem_L2Graph _ _).2 hcd
    have h := (Submodule.mem_orthogonal _ _).1 horth _ hm
    change inner ℂ (toLp 2 (c,d)) (toLp 2 (f,0)-p) = 0 at h
    rw [inner_sub_right,WithLp.prod_inner_apply,WithLp.prod_inner_apply] at h
    change inner ℂ c f + inner ℂ d 0 - (inner ℂ c a + inner ℂ d y)=0 at h
    rw [inner_zero_right,add_zero] at h
    change inner ℂ d y - inner ℂ c (f-a)=0
    rw [inner_sub_right,sub_eq_zero.mp h,add_sub_cancel_left,sub_self]
  rw [gram_actual_graph]
  exact ⟨y,hg,hAdj⟩

/-- The actual graph-minimizer + cutoff-complement construction gives
strong resolvent convergence at -1 for the original full rectangular
positive Gram, for every Hilbert state. -/
theorem rectangular_resolvent_strong (W : Word b) (f : H) :
    Tendsto (fun J : ℕ => resolventJ b cap hf W J f) atTop (𝓝 (resolventLimit b W f)) := by
  have hG := Gcut_projection_strong b cap hf W (toLp 2 (f,0))
  have hp : Tendsto (fun J : ℕ => (ofLp (finiteGraphProjection b cap hf W J f)).1) atTop
      (𝓝 (resolventLimit b W f)) :=
    (WithLp.continuous_fst (p:=2) (α:=H) (β:=H)).continuousAt.tendsto.comp hG
  have hP := cutP_strong b cap hf f
  unfold resolventJ
  have hc : Tendsto (fun _ : ℕ => f) atTop (𝓝 f) := tendsto_const_nhds
  simpa using (hp.add hc).sub hP

#print axioms rect_true_graph
#print axioms finite_resolvent_equation
#print axioms closed_resolvent_equation
#print axioms rectangular_resolvent_strong
end
end LQG.Canonical.HLLRectangularResolvent
