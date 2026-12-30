import LQG.Canonical.HLLActualGaussRestriction
import LQG.Canonical.HLLClosedGraphCutLimit

/-! Actual normalized Gauss reduction of a true essentially
self-adjoint symmetric original Haar word. The finite-core orthogonal
projection and inclusion are the original J/P maps; their effect on
the full MINIMAL CLOSED graph is proved before comparing adjoints. -/
namespace LQG.Canonical.HLLActualGaussReductionESA
open Set
open scoped InnerProductSpace LinearPMap
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Graph.Spin.PW LQG.Kinematics.Graph.Spin.Block
open LQG.Canonical.ReducedDustSpinCore LQG.Canonical.HLLNativeFiniteWords
open LQG.Canonical.HLLActualGaussSpinCore LQG.Canonical.HLLActualGaussRestriction
open LQG.Canonical.HLLActualCoreGaugeAction LQG.Canonical.HLLFiniteCoreStarAlgebra
open LQG.Canonical.HLLClosedGraphCutLimit
noncomputable section
variable {V E : Type*} [Fintype V] [Fintype E] (Γ : Graph V E)

theorem reducedSym (W : Word (basis E)) (hs : W.backward=W.forward) :
    (actualGaussWord Γ W).backward=(actualGaussWord Γ W).forward := by
  change (P Γ).comp (W.backward.comp (J Γ))=(P Γ).comp (W.forward.comp (J Γ))
  rw [hs]

/-- Full finite-spin Haar projection commutes with the symmetric
word, by the actual inclusion/pairing and its exact invariant-domain
restriction. The complement of the Gauss subspace is not discarded
by assuming an abstract projection relation. -/
theorem project_word (W : Word (basis E))
    (hs : W.backward=W.forward)
    (hi : ∀ g : V→SU2,gaugeAlg Γ g (ofWord (basis E) W)=ofWord (basis E) W)
    (x : preCore (E:=E)) :
    P Γ (W.forward x)=(actualGaussWord Γ W).forward (P Γ x) := by
  let A := actualGaussWord Γ W
  have hpair (z : invariantCore Γ) :
      inner ℂ z.val (P Γ (W.forward x) : Γ.gaussSpace)=
        inner ℂ z.val (A.forward (P Γ x) : Γ.gaussSpace) := by
    calc
      _ = inner ℂ (J Γ z : Space E) (W.forward x : Space E) := (J_P_adjoint Γ z _).symm
      _ = inner ℂ (W.forward (J Γ z) : Space E) x.val := by
        rw [W.pairing,hs]
      _ = inner ℂ (J Γ (A.forward z) : Space E) x.val := by
        rw [show J Γ (A.forward z)=W.forward (J Γ z) from gauss_word_exact Γ W hi z]
      _ = inner ℂ (A.forward z : Γ.gaussSpace) (P Γ x : Γ.gaussSpace) :=
        J_P_adjoint Γ (A.forward z) x
      _ = _ := by rw [A.pairing,show A.backward=A.forward from reducedSym Γ W hs]
  let z : invariantCore Γ := P Γ (W.forward x)-A.forward (P Γ x)
  have hz : inner ℂ z.val z.val=0 := by
    change inner ℂ z.val ((P Γ (W.forward x) : Γ.gaussSpace)-
      (A.forward (P Γ x) : Γ.gaussSpace))=0
    rw [inner_sub_right,hpair z,sub_self]
  have hzero := inner_self_eq_zero.mp hz
  change (P Γ (W.forward x) : Γ.gaussSpace)-
    (A.forward (P Γ x) : Γ.gaussSpace)=0 at hzero
  exact Subtype.ext (sub_eq_zero.mp hzero)

/-- Actual unbounded graph embedding from the Gauss closed graph
into the full closed Haar graph. --/
def inclPair (z : Γ.gaussSpace×Γ.gaussSpace) : Space E×Space E :=
  (z.1.val,z.2.val)

def projPair (z : Space E×Space E) : Γ.gaussSpace×Γ.gaussSpace :=
  (Γ.gaussSpace.orthogonalProjectionOnto z.1,Γ.gaussSpace.orthogonalProjectionOnto z.2)

theorem inclPair_cont : Continuous (inclPair Γ) :=
  (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)

theorem projPair_cont : Continuous (projPair Γ) :=
  (Γ.gaussSpace.orthogonalProjectionOnto.continuous.comp continuous_fst).prodMk
    (Γ.gaussSpace.orthogonalProjectionOnto.continuous.comp continuous_snd)

theorem proj_incl_pair (z : Γ.gaussSpace×Γ.gaussSpace) :
    projPair Γ (inclPair Γ z)=z := by
  apply Prod.ext <;> exact Γ.gaussSpace.orthogonalProjectionOnto_mem_subspace_eq_self _

theorem incl_core_graph (W : Word (basis E))
    (hi : ∀ g : V→SU2,gaugeAlg Γ g (ofWord (basis E) W)=ofWord (basis E) W)
    (z : Γ.gaussSpace×Γ.gaussSpace)
    (hz : z∈(T0 (gaussBasis Γ) (actualGaussWord Γ W)).graph) :
    inclPair Γ z ∈ (T0 (basis E) W).graph := by
  let A := actualGaussWord Γ W
  obtain ⟨x,hx,hy⟩ := (LinearPMap.mem_graph_iff _).1 hz
  change ↥(invariantCore Γ) at x
  have hxy : (A.forward x : Γ.gaussSpace)=z.2 := ((word_reconstruction A x).1.symm.trans hy)
  have h := T0_graph (basis E) W (J Γ x)
  have hh := gauss_word_exact Γ W hi x
  change ((J Γ x : Space E),(W.forward (J Γ x) : Space E)) ∈ (T0 (basis E) W).graph at h
  rw [←hh] at h
  change (((x.val : Γ.gaussSpace) : Space E),((A.forward x : Γ.gaussSpace) : Space E))∈
    (T0 (basis E) W).graph at h
  rw [hx,hxy] at h
  exact h

theorem proj_core_graph (W : Word (basis E)) (hs : W.backward=W.forward)
    (hi : ∀ g : V→SU2,gaugeAlg Γ g (ofWord (basis E) W)=ofWord (basis E) W)
    (z : Space E×Space E) (hz : z∈(T0 (basis E) W).graph) :
    projPair Γ z∈(T0 (gaussBasis Γ) (actualGaussWord Γ W)).graph := by
  obtain ⟨x,hx,hy⟩ := (LinearPMap.mem_graph_iff _).1 hz
  change ↥(preCore (E:=E)) at x
  have hxy : (W.forward x : Space E)=z.2 := ((word_reconstruction W x).1.symm.trans hy)
  have h := T0_graph (gaussBasis Γ) (actualGaussWord Γ W) (P Γ x)
  rw [←project_word Γ W hs hi] at h
  change (Γ.gaussSpace.orthogonalProjectionOnto x.val,Γ.gaussSpace.orthogonalProjectionOnto (W.forward x).val)∈
    (T0 (gaussBasis Γ) (actualGaussWord Γ W)).graph at h
  rw [hx,hxy] at h
  exact h

/-- Projection and inclusion extend to the true graph closures via
continuous images of the actual dense finite-spin graph sets. -/
theorem incl_closed_graph (W : Word (basis E))
    (hi : ∀ g : V→SU2,gaugeAlg Γ g (ofWord (basis E) W)=ofWord (basis E) W)
    (z : Γ.gaussSpace×Γ.gaussSpace)
    (hz : z∈(T0 (gaussBasis Γ) (actualGaussWord Γ W)).closure.graph) :
    inclPair Γ z ∈ (T0 (basis E) W).closure.graph := by
  let A := actualGaussWord Γ W
  rw [←(T0_closable (gaussBasis Γ) A).graph_closure_eq_closure_graph] at hz
  rw [←(T0_closable (basis E) W).graph_closure_eq_closure_graph]
  apply closure_mono _ (mem_closure_image (inclPair_cont Γ).continuousAt hz)
  rintro _ ⟨p,hp,rfl⟩
  exact incl_core_graph Γ W hi p hp

theorem proj_closed_graph (W : Word (basis E)) (hs : W.backward=W.forward)
    (hi : ∀ g : V→SU2,gaugeAlg Γ g (ofWord (basis E) W)=ofWord (basis E) W)
    (z : Space E×Space E) (hz : z∈(T0 (basis E) W).closure.graph) :
    projPair Γ z∈(T0 (gaussBasis Γ) (actualGaussWord Γ W)).closure.graph := by
  let A := actualGaussWord Γ W
  rw [←(T0_closable (basis E) W).graph_closure_eq_closure_graph] at hz
  rw [←(T0_closable (gaussBasis Γ) A).graph_closure_eq_closure_graph]
  apply closure_mono _ (mem_closure_image (projPair_cont Γ).continuousAt hz)
  rintro _ ⟨p,hp,rfl⟩
  exact proj_core_graph Γ W hs hi p hp

/-- The actual original normalized Gauss core restriction is
essentially self-adjoint whenever the genuine full Haar word is.
Both closed graph inclusions are proved through the true projection
and inclusion; the adjoint test uses every vector in the full
closed graph, not an assumed core of its adjoint. -/
theorem actualGaussReductionESA (W : Word (basis E)) (hs : W.backward=W.forward)
    (hi : ∀ g : V→SU2,gaugeAlg Γ g (ofWord (basis E) W)=ofWord (basis E) W)
    (hfull : IsSelfAdjoint (T0 (basis E) W).closure) :
    IsSelfAdjoint (T0 (gaussBasis Γ) (actualGaussWord Γ W)).closure := by
  let S := (T0 (gaussBasis Γ) (actualGaussWord Γ W)).closure
  let T := (T0 (basis E) W).closure
  have hdS : Dense (S.domain : Set Γ.gaussSpace) :=
    (spinCore_dense (gaussBasis Γ)).mono (T0 (gaussBasis Γ) (actualGaussWord Γ W)).le_closure.1
  have hT : T.graph.adjoint=T.graph := by
    rw [←LinearPMap.adjoint_graph_eq_graph_adjoint hfull.dense_domain,
      LinearPMap.isSelfAdjoint_def.mp hfull]
  change IsSelfAdjoint S
  rw [LinearPMap.isSelfAdjoint_def]
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint hdS]
  ext p
  constructor
  · intro hp
    have htest : inclPair Γ p∈T.graph.adjoint := by
      apply (Submodule.mem_adjoint_iff _ _).2
      intro a b hab
      have hproj := proj_closed_graph Γ W hs hi (a,b) hab
      have hh := (Submodule.mem_adjoint_iff _ _).1 hp
        (Γ.gaussSpace.orthogonalProjectionOnto a) (Γ.gaussSpace.orthogonalProjectionOnto b) hproj
      simpa only [inclPair,Γ.gaussSpace.inner_orthogonalProjectionOnto_eq_of_mem_right] using hh
    rw [hT] at htest
    have hp' := proj_closed_graph Γ W hs hi (inclPair Γ p) htest
    rw [proj_incl_pair] at hp'
    exact hp'
  · intro hp
    have hp' : inclPair Γ p∈T.graph := incl_closed_graph Γ W hi p hp
    rw [←hT] at hp'
    apply (Submodule.mem_adjoint_iff _ _).2
    intro a b hab
    have h := incl_closed_graph Γ W hi (a,b) hab
    exact (Submodule.mem_adjoint_iff _ _).1 hp' a.val b.val h

#print axioms project_word
#print axioms incl_closed_graph
#print axioms proj_closed_graph
#print axioms actualGaussReductionESA
end
end LQG.Canonical.HLLActualGaussReductionESA
