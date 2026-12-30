import LQG.Canonical.HLLActualVertexVolumeGauge
import LQG.Canonical.HLLActualGaugeHolonomyCovariance
import LQG.Canonical.HLLVectorWordGrowth

/-! Exact reorientation of the original HLL finite-spin core: true
edge inversion preserves every spin cap, interchanges the two actual
fundamental multiplication entries, and is a unitary conjugation of
both genuine word and adjoint. This transfers the rooted one-volume
commutator growth to the actual incoming/outgoing vertex. -/
namespace LQG.Canonical.HLLActualReorientationBand
open Matrix Finset
open scoped Matrix InnerProductSpace
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Graph.Spin.PW LQG.Kinematics.Graph.Spin.Block
open LQG.Canonical.ReducedDustSpinCore LQG.Canonical.HLLNativeFiniteWords
open LQG.Canonical.HLLActualGaussSpinCore LQG.Canonical.HLLActualHaarHolonomyWord
open LQG.Canonical.HLLActualSpinReorientation LQG.Canonical.HLLActualGaugeHolonomyCovariance
open LQG.Canonical.HLLActualSpinCutProjection LQG.Canonical.HLLActualHolonomyBandGrowth
open LQG.Canonical.HLLActualVertexVolumeGauge LQG.Canonical.HLLActualALVolumeWord
open LQG.Canonical.HLLVectorWordGrowth
noncomputable section
variable {E : Type} [Fintype E]

theorem reoL2_cut (r : E→Bool) (J : ℕ) (x : Space E)
    (hx : x∈cut (basis E) rawCap J) :
    reoL2 r x∈cut (basis E) rawCap J := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s,hs,rfl⟩ := hx
    let n : E→ℕ := fun e=>(s e).twiceJ
    let p : Indices n := fun e=>⟨(s e).src,(s e).tgt⟩
    have hm : basis E s=mode n p := by rw [basis_apply]; rfl
    rw [hm,reo_mode_expansion]
    apply Submodule.sum_mem
    intro q _
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨labels n q,by change rawCap (labels n q)≤J; exact hs,
      by rw [basis_apply]; rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

theorem reoCore_cut (r : E→Bool) (J : ℕ) (x : preCore (E:=E))
    (hx : x.val∈cut (basis E) rawCap J) :
    (reoCore r x).val∈cut (basis E) rawCap J :=
  reoL2_cut r J x.val hx

theorem reo_entry_forward (r : E→Bool) (e : E) (i j : Fin 2) (x : preCore (E:=E)) :
    reoCore r ((entryWord e i j).forward x)=
      if r e then (entryWord e j i).backward (reoCore r x)
      else (entryWord e i j).forward (reoCore r x) := by
  let f := reprCore x
  have hf : embed f=x.val := reprCore_embed x
  have hreo : embed (f.comp (reoC r))=(reoCore r x).val := by rw [←reoL2_embed,hf,reoCore_value]
  apply Subtype.ext
  by_cases he : r e
  · simp only [he,if_true,reoCore_value]
    rw [entry_rep e i j x f hf,reoL2_embed,adj_entry_rep e j i (reoCore r x) _ hreo]
    apply congrArg (embed (E:=E))
    ext a
    change (reorient r a e).val i j * f (reorient r a)=
      star ((a e).val j i)*f (reorient r a)
    simp only [reorient,he,if_true]
    rfl
  · rw [if_neg he,reoCore_value]
    rw [entry_rep e i j x f hf,reoL2_embed,entry_rep e i j (reoCore r x) _ hreo]
    apply congrArg (embed (E:=E))
    ext a
    change (reorient r a e).val i j * f (reorient r a)=
      (a e).val i j*f (reorient r a)
    simp [reorient,he]

theorem reo_entry_backward (r : E→Bool) (e : E) (i j : Fin 2) (x : preCore (E:=E)) :
    reoCore r ((entryWord e i j).backward x)=
      if r e then (entryWord e j i).forward (reoCore r x)
      else (entryWord e i j).backward (reoCore r x) := by
  let f := reprCore x
  have hf : embed f=x.val := reprCore_embed x
  have hreo : embed (f.comp (reoC r))=(reoCore r x).val := by rw [←reoL2_embed,hf,reoCore_value]
  apply Subtype.ext
  by_cases he : r e
  · simp only [he,if_true,reoCore_value]
    rw [adj_entry_rep e i j x f hf,reoL2_embed,entry_rep e j i (reoCore r x) _ hreo]
    apply congrArg (embed (E:=E))
    ext a
    change star ((reorient r a e).val i j) * f (reorient r a)=
      (a e).val j i*f (reorient r a)
    simp only [reorient,he,if_true]
    change star (star ((a e).val j i))*f (reorient r a)=_
    rw [star_star]
  · rw [if_neg he,reoCore_value]
    rw [adj_entry_rep e i j x f hf,reoL2_embed,adj_entry_rep e i j (reoCore r x) _ hreo]
    apply congrArg (embed (E:=E))
    ext a
    change star ((reorient r a e).val i j) * f (reorient r a)=
      star ((a e).val i j)*f (reorient r a)
    simp [reorient,he]

private theorem word_eq (A B : Word (basis E)) (hF : A.forward=B.forward)
    (hB : A.backward=B.backward) : A=B := by
  cases A; cases B
  simp_all

def reoWord (r : E→Bool) (W : Word (basis E)) : Word (basis E) :=
  let U := (reoCore r).toLinearMap
  ⟨U.comp (W.forward.comp U),U.comp (W.backward.comp U),by
    intro x y
    let A := reoCore r
    have hi (a b : preCore (E:=E)) : inner ℂ (A a : Space E) b.val =
        inner ℂ a.val (A b : Space E) := by
      have hh := A.inner_map_map a (A b)
      change inner ℂ (A a : Space E) (A (A b) : Space E)=inner ℂ a.val (A b : Space E) at hh
      rw [reoCore_involution] at hh
      exact hh
    change inner ℂ (A (W.forward (A x)) : Space E) y.val =
      inner ℂ x.val (A (W.backward (A y)) : Space E)
    rw [hi,W.pairing,←hi]⟩

theorem reoWord_involution (r : E→Bool) (W : Word (basis E)) :
    reoWord r (reoWord r W)=W := by
  apply word_eq
  · apply LinearMap.ext
    intro x
    change reoCore r (reoCore r (W.forward (reoCore r (reoCore r x))))=W.forward x
    rw [reoCore_involution,reoCore_involution]
  · apply LinearMap.ext
    intro x
    change reoCore r (reoCore r (W.backward (reoCore r (reoCore r x))))=W.backward x
    rw [reoCore_involution,reoCore_involution]

theorem reoWord_entry (r : E→Bool) (e : E) (i j : Fin 2) :
    reoWord r (entryWord e i j)=
      if r e then adj (entryWord e j i) else entryWord e i j := by
  by_cases he : r e
  · simp only [he,if_true]
    apply word_eq
    · apply LinearMap.ext
      intro x
      change reoCore r ((entryWord e i j).forward (reoCore r x))=(entryWord e j i).backward x
      rw [reo_entry_forward,if_pos he,reoCore_involution]
    · apply LinearMap.ext
      intro x
      change reoCore r ((entryWord e i j).backward (reoCore r x))=(entryWord e j i).forward x
      rw [reo_entry_backward,if_pos he,reoCore_involution]
  · rw [if_neg he]
    apply word_eq
    · apply LinearMap.ext
      intro x
      change reoCore r ((entryWord e i j).forward (reoCore r x))=(entryWord e i j).forward x
      rw [reo_entry_forward,if_neg he,reoCore_involution]
    · apply LinearMap.ext
      intro x
      change reoCore r ((entryWord e i j).backward (reoCore r x))=(entryWord e i j).backward x
      rw [reo_entry_backward,if_neg he,reoCore_involution]

theorem reoWord_growth (r : E→Bool) (W : Word (basis E)) (p : ℕ)
    (hW : Growth rawCap p W) : Growth rawCap p (reoWord r W) := by
  obtain ⟨s,C,hC,hW⟩ := hW
  refine ⟨s,C,hC,fun J x hx=>?_⟩
  obtain ⟨hF,hB,hNF,hNB⟩ := hW J (reoCore r x) (reoCore_cut r J x hx)
  have hn (y : preCore (E:=E)) : ‖(reoCore r y : Space E)‖=‖y.val‖ := (reoCore r).norm_map y
  refine ⟨reoCore_cut r (J+s) _ hF,reoCore_cut r (J+s) _ hB,?_,?_⟩
  · change ‖(reoCore r (W.forward (reoCore r x)) : Space E)‖≤_
    rw [hn,←hn x]
    exact hNF
  · change ‖(reoCore r (W.backward (reoCore r x)) : Space E)‖≤_
    rw [hn,←hn x]
    exact hNB

theorem reoWord_comp (r : E→Bool) (W X : Word (basis E)) :
    reoWord r (comp W X)=comp (reoWord r W) (reoWord r X) := by
  apply word_eq
  · apply LinearMap.ext
    intro x
    change reoCore r (W.forward (X.forward (reoCore r x)))=
      reoCore r (W.forward (reoCore r (reoCore r (X.forward (reoCore r x)))))
    rw [reoCore_involution]
  · apply LinearMap.ext
    intro x
    change reoCore r (X.backward (W.backward (reoCore r x)))=
      reoCore r (X.backward (reoCore r (reoCore r (W.backward (reoCore r x)))))
    rw [reoCore_involution]

theorem reoWord_add (r : E→Bool) (W X : Word (basis E)) :
    reoWord r (HLLNativeFiniteWords.add W X)=HLLNativeFiniteWords.add (reoWord r W) (reoWord r X) := by
  apply word_eq
  · apply LinearMap.ext
    intro x
    change reoCore r (W.forward (reoCore r x)+X.forward (reoCore r x))=_
    rw [map_add] <;> rfl
  · apply LinearMap.ext
    intro x
    change reoCore r (W.backward (reoCore r x)+X.backward (reoCore r x))=_
    rw [map_add] <;> rfl

theorem reoWord_scale (r : E→Bool) (c : ℂ) (W : Word (basis E)) :
    reoWord r (HLLNativeFiniteWords.scale c W)=HLLNativeFiniteWords.scale c (reoWord r W) := by
  apply word_eq
  · apply LinearMap.ext
    intro x
    change reoCore r (c • W.forward (reoCore r x))=_
    rw [map_smul] <;> rfl
  · apply LinearMap.ext
    intro x
    change reoCore r (star c • W.backward (reoCore r x))=_
    rw [map_smul] <;> rfl

theorem reoWord_comm (r : E→Bool) (W X : Word (basis E)) :
    reoWord r (HLLNativeFiniteWords.comm W X)=HLLNativeFiniteWords.comm (reoWord r W) (reoWord r X) := by
  unfold HLLNativeFiniteWords.comm HLLNativeFiniteWords.sub
  rw [reoWord_add,reoWord_scale,reoWord_comp,reoWord_comp]

private theorem vol_comm_adj [LinearOrder E] (κ : ℝ) (T : E→LQG.Geometry.FluxTetrahedron.V)
    (W : Word (basis E)) :
    HLLNativeFiniteWords.comm (volWord T κ) (adj W) =
      HLLNativeFiniteWords.scale (-1) (adj (HLLNativeFiniteWords.comm (volWord T κ) W)) := by
  apply word_eq
  · apply LinearMap.ext
    intro x
    simp only [HLLNativeFiniteWords.comm,HLLNativeFiniteWords.sub,HLLNativeFiniteWords.add,
      HLLNativeFiniteWords.scale,HLLNativeFiniteWords.comp,adj,volWord,LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,
      star_neg,star_one,neg_one_smul]
    abel
  · apply LinearMap.ext
    intro x
    simp only [HLLNativeFiniteWords.comm,HLLNativeFiniteWords.sub,HLLNativeFiniteWords.add,
      HLLNativeFiniteWords.scale,HLLNativeFiniteWords.comp,adj,volWord,LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,
      star_neg,star_one,neg_one_smul]
    abel

variable {V :Type} [Fintype V] [LinearOrder E] (Γ : Graph V E)

/-- Actual incoming/outgoing vertex volume commutator linear growth,
from the already established rooted growth of every original
fundamental forward word. Reversed edges use its exact adjoint,
not a newly bounded artificial compression. -/
theorem vertex_comm_growth (κ : ℝ) (T : VertexTangents Γ) (v : V)
    (hroot : ∀ e i j,Growth rawCap 1 (HLLNativeFiniteWords.comm (volWord (T.tangent v) κ) (entryWord e i j)))
    (e : E) (i j : Fin 2) :
    Growth rawCap 1 (HLLNativeFiniteWords.comm (vertexVolWord Γ T κ v) (entryWord e i j)) := by
  let r := revAt Γ v
  let W := if r e then adj (entryWord e j i) else entryWord e i j
  have he : entryWord e i j=reoWord r W := by
    have hh := reoWord_entry r e i j
    change reoWord r (entryWord e i j)=W at hh
    rw [←hh,reoWord_involution]
  have hv : vertexVolWord Γ T κ v=reoWord r (volWord (T.tangent v) κ) := rfl
  rw [he,hv,←reoWord_comm]
  apply reoWord_growth
  dsimp only [W]
  by_cases hr : r e
  · rw [if_pos hr,vol_comm_adj]
    exact growth_scale rawCap (growth_adj rawCap (hroot e j i)) (-1)
  · rw [if_neg hr]
    exact hroot e i j

#print axioms reoCore_cut
#print axioms reo_entry_forward
#print axioms reo_entry_backward
#print axioms reoWord_growth
#print axioms vertex_comm_growth
end
end LQG.Canonical.HLLActualReorientationBand
