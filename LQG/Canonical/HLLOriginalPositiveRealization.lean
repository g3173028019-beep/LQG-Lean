import LQG.Canonical.HLLActualSignedPrimitiveGauge
import LQG.Canonical.HLLActualCubicTorus
import LQG.Canonical.HLLActualVolumeScale
import LQG.Canonical.HLLActualPhysicalZeroSector

/-! The completed original finite-HLL Gauss Hilbert operator bridge,
applying the checked physical local AL volume and actual holonomy
words to the repaired positive root/closed form construction, exact
Gauss restriction, Stone dynamics and true domain-zero criterion.
This is the source Eqs.(30–36) realization used by the existing
canonical-dust-physical-root-approximation proof note. -/
namespace LQG.Canonical.HLLOriginalPositiveRealization
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Graph.Spin.PW LQG.Kinematics.Graph.Spin.Block
open LQG.Canonical.ReducedDustSpinCore LQG.Canonical.HLLNativeFiniteWords
open LQG.Canonical.ReducedDustActualPositiveHamiltonian
open LQG.Canonical.ReducedDustHilbertOperators LQG.Canonical.ReducedDustGramOperator
open LQG.Canonical.HLLActualGaussSpinCore LQG.Canonical.HLLActualGaussRestriction
open LQG.Canonical.HLLActualVertexVolumeGauge LQG.Canonical.HLLActualVolumeScale
open LQG.Canonical.HLLActualCloverCovariance LQG.Canonical.HLLActualSignedPrimitiveGauge
open LQG.Canonical.HLLActualCoreGaugeAction LQG.Canonical.HLLFiniteCoreStarAlgebra
open LQG.Canonical.HLLActualPhysicalZeroSector
open scoped Matrix InnerProductSpace LinearPMap
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 80000
variable {V E : Type} [Fintype V] [Fintype E] [LinearOrder E] (Γ : Graph V E)

structure Params where
  beta : ℝ
  kappa : ℝ
  lp2 : ℝ
  hbar : ℝ
  cosmological : ℝ
  brown : Bool

def Params.alpha (p : Params) : ℂ := if p.brown then 1 else 0

def actualVolume (T : VertexTangents Γ) (p : Params) : V → Word (basis E) :=
  vertexVolWord Γ T (alScale p.beta p.lp2)

def signed (C : Clover Γ) (T : VertexTangents Γ) (p : Params) (v : V) : Word (basis E) :=
  hllCompletePrimitive p.beta p.kappa p.lp2 p.hbar p.cosmological p.alpha
    (hC Γ C) (hiC Γ C) (pC Γ C) (actualVolume Γ T p) v

theorem signed_invariant (C : Clover Γ) (T : VertexTangents Γ) (p : Params) (v : V)
    (g : V → SU2) :
    gaugeAlg Γ g (ofWord (basis E) (signed Γ C T p v)) =
      ofWord (basis E) (signed Γ C T p v) :=
  full_M_invariance Γ g C (actualVolume Γ T p)
    (fun w => vertexVol_invariant Γ T (alScale p.beta p.lp2) w g)
    p.beta p.kappa p.lp2 p.hbar p.cosmological p.alpha v

def gaussSigned (C : Clover Γ) (T : VertexTangents Γ) (p : Params) (v : V) :
    Word (gaussBasis Γ) := actualGaussWord Γ (signed Γ C T p v)

theorem actual_signed_restriction (C : Clover Γ) (T : VertexTangents Γ) (p : Params) (v : V)
    (x : invariantCore Γ) :
    J Γ ((gaussSigned Γ C T p v).forward x) = (signed Γ C T p v).forward (J Γ x) :=
  gauss_word_exact Γ (signed Γ C T p v) (signed_invariant Γ C T p v) x

theorem actual_signed_adjoint_restriction (C : Clover Γ) (T : VertexTangents Γ) (p : Params) (v : V)
    (x : invariantCore Γ) :
    J Γ ((gaussSigned Γ C T p v).backward x) = (signed Γ C T p v).backward (J Γ x) :=
  gauss_word_exact_adjoint Γ (signed Γ C T p v) (signed_invariant Γ C T p v) x

def sourceSigned (C : Clover Γ) (T : VertexTangents Γ) (p : Params) (v : V) :
    Γ.gaussSpace →ₗ.[ℂ] Γ.gaussSpace where
  domain := invariantCore Γ
  toFun := (invariantCore Γ).subtype.comp (gaussSigned Γ C T p v).forward

def sourceAdjoint (C : Clover Γ) (T : VertexTangents Γ) (p : Params) (v : V) :
    Γ.gaussSpace →ₗ.[ℂ] Γ.gaussSpace where
  domain := invariantCore Γ
  toFun := (invariantCore Γ).subtype.comp (gaussSigned Γ C T p v).backward

theorem actual_native_core (C : Clover Γ) (T : VertexTangents Γ) (p : Params) :
    NativeWordCore (invariantCore Γ) (sourceSigned Γ C T p) (sourceAdjoint Γ C T p) where
  dense := spinCore_dense (gaussBasis Γ)
  sourceDomain _ := rfl
  formalDomain _ := rfl
  pairing v x y := (gaussSigned Γ C T p v).pairing x y
  preserves v x := ((gaussSigned Γ C T p v).forward x).property

/-- The genuine quantum Hamiltonian for the specified original
minimal signed realization, with exact true joint zero criterion and
the whole Gauss Hilbert unitary propagation. No assumed model-side
primitives, matrix kernels, gauge restriction or atom estimates remain
in this statement. Only universal spectral and Stone existence. -/
theorem actual_physical_prop_zero (C : Clover Γ) (T : VertexTangents Γ) (p : Params)
    (roots : SpectralOcticRoot Γ.gaussSpace) (stone : StoneTheorem Γ.gaussSpace) :
    ∃ R : V → Γ.gaussSpace →ₗ.[ℂ] Γ.gaussSpace,
      (∀ v, IsSelfAdjoint (R v) ∧ Positive (R v) ∧ ∀ x y,
        powerGraph (R v) 8 x y ↔ (x,y) ∈ (gram (sourceSigned Γ C T p v).closure).graph) ∧
      IsSelfAdjoint (gram (stack R)) ∧ Positive (gram (stack R)) ∧
      Nonempty (PhysicalStoneGroup (gram (stack R))) ∧
      (∀ x : Γ.gaussSpace, (x,0) ∈ (gram (stack R)).graph ↔
        ∀ v, (x,0) ∈ (sourceSigned Γ C T p v).closure.graph) := by
  have h := actual_native_core Γ C T p
  obtain ⟨R,hR,hD,_,hd,hSA,hpos⟩ :=
    original_positive_Hamiltonian roots (invariantCore Γ) (sourceSigned Γ C T p) (sourceAdjoint Γ C T p) h
  exact ⟨R,hR,hSA,hpos,stone _ hSA,
    joint_zero_actual (invariantCore Γ) (sourceSigned Γ C T p) (sourceAdjoint Γ C T p) R h hR hD hd⟩

#print axioms signed_invariant
#print axioms actual_signed_restriction
#print axioms actual_native_core
#print axioms actual_physical_prop_zero
end
end LQG.Canonical.HLLOriginalPositiveRealization
