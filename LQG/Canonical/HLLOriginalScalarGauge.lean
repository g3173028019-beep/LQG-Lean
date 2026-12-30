import LQG.Canonical.HLLActualGaussianKernel
import LQG.Canonical.HLLOriginalPositiveRealization

/-! Original Gaussian scalar domain consequence for the prior
canonical-dust-vector-operator-closure proof. The true scalar word
is defined by the same original holonomies, volume, global K and
Lorentzian nested words as the complete signed Hamiltonian. -/
namespace LQG.Canonical.HLLOriginalScalarGauge
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Graph.Spin.PW LQG.Kinematics.Graph.Spin.Block
open LQG.Canonical.ReducedDustSpinCore LQG.Canonical.HLLNativeFiniteWords
open LQG.Canonical.HLLActualGaussSpinCore LQG.Canonical.HLLActualGaussRestriction
open LQG.Canonical.HLLActualVertexVolumeGauge LQG.Canonical.HLLActualVolumeScale
open LQG.Canonical.HLLActualCloverCovariance LQG.Canonical.HLLActualSignedPrimitiveGauge
open LQG.Canonical.HLLActualLorentzGauge LQG.Canonical.HLLActualEuclideanVectorGauge
open LQG.Canonical.HLLOriginalPositiveRealization LQG.Canonical.HLLActualCoreGaugeAction
open LQG.Canonical.HLLFiniteCoreStarAlgebra LQG.Canonical.HLLClosedGraphCutLimit
open LQG.Canonical.HLLActualGaussianKernel
open scoped LinearPMap InnerProductSpace
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 60000
attribute [local irreducible] gaussBasis
variable {V E : Type} [Fintype V] [Fintype E] [LinearOrder E] (Γ : Graph V E)

def C0 (C : Clover Γ) (T : VertexTangents Γ) (p : Params) (v : V) : Word (basis E) :=
  hllEuclidean p.beta p.kappa p.lp2 (hC Γ C v) (hiC Γ C v) (pC Γ C v) (actualVolume Γ T p v)

def Kword (C : Clover Γ) (T : VertexTangents Γ) (p : Params) : Word (basis E) :=
  hllK p.hbar p.beta (C0 Γ C T p) (actualVolume Γ T p)

def CL (C : Clover Γ) (T : VertexTangents Γ) (p : Params) (v : V) : Word (basis E) :=
  hllLorentz p.beta p.kappa p.lp2 (hC Γ C v) (hiC Γ C v) (Kword Γ C T p) (actualVolume Γ T p v)

def scalarRaw (C : Clover Γ) (T : VertexTangents Γ) (p : Params) (v : V) : Word (basis E) :=
  hllScalar p.beta p.kappa p.cosmological (C0 Γ C T p v) (CL Γ C T p v) (actualVolume Γ T p v)

def vectorRaw (C : Clover Γ) (T : VertexTangents Γ) (p : Params) (v : V) (a : Fin 3) : Word (basis E) :=
  hllVector a p.beta p.kappa p.lp2 (hC Γ C v) (hiC Γ C v) (pC Γ C v) (actualVolume Γ T p v)

theorem scalar_invariant (C : Clover Γ) (T : VertexTangents Γ) (p : Params) (v : V)
    (g : V → SU2) : fixedWord Γ g (scalarRaw Γ C T p v) := by
  have hVol (w : V) : fixedWord Γ g (actualVolume Γ T p w) :=
    vertexVol_invariant Γ T (alScale p.beta p.lp2) w g
  have hC0 (w : V) : fixedWord Γ g (C0 Γ C T p w) :=
    euclidean_invariance Γ g C w _ (hVol w) p.beta p.kappa p.lp2
  have hk : fixedWord Γ g (Kword Γ C T p) :=
    fixed_scale Γ g _ _ (fixed_comm Γ g _ _ (fixed_sum Γ g _ hC0) (fixed_sum Γ g _ hVol))
  have hcl : fixedWord Γ g (CL Γ C T p v) :=
    lorentz_invariance Γ g C v _ _ hk (hVol v) p.beta p.kappa p.lp2
  exact fixed_add Γ g _ _ (fixed_add Γ g _ _ (hC0 v) (fixed_scale Γ g _ _ hcl))
    (fixed_scale Γ g _ _ (hVol v))

def scalarGauss (C : Clover Γ) (T : VertexTangents Γ) (p : Params) (v : V) :=
  actualGaussWord Γ (scalarRaw Γ C T p v)


#print axioms scalar_invariant
end
end LQG.Canonical.HLLOriginalScalarGauge
