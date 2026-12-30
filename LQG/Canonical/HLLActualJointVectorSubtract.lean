import LQG.Canonical.HLLActualJointVectorSquare
import LQG.Canonical.HLLVectorKernelAlgebra

/-! Original Gaussian/Brown signed primitives imply the true weak
vector-square zero on every actual normalized Gauss test, by operator
subtraction, not a finite expectation or classical equation. The
upgrade to the strong domain is separated into the ESA theorem. -/
namespace LQG.Canonical.HLLActualJointVectorSubtract
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Graph.Spin.PW LQG.Kinematics.Graph.Spin.Block
open LQG.Canonical.ReducedDustSpinCore LQG.Canonical.HLLNativeFiniteWords
open LQG.Canonical.HLLActualGaussSpinCore HLLActualGaussRestriction
open HLLActualVertexVolumeGauge HLLActualVolumeScale HLLActualCloverCovariance
open HLLOriginalPositiveRealization HLLOriginalScalarGauge HLLOriginalScalarWord
open HLLClosedGraphCutLimit HLLActualGaussRestriction HLLActualEuclideanVectorGauge
open HLLFiniteCoreStarAlgebra HLLActualCoreGaugeAction HLLActualJointVectorSquare
open ReducedDustActualPositiveHamiltonian HLLVectorKernelAlgebra
open scoped LinearPMap InnerProductSpace
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 50000

variable {V E : Type} [Fintype V] [Fintype E] [LinearOrder E] (Γ : Graph V E)
attribute [local irreducible] gaussBasis

theorem signed_eq_M (C : Clover Γ) (T : VertexTangents Γ) (p : Params) (v : V) :
    signed Γ C T p v=hllMMinus p.alpha (scalarRaw Γ C T p v) (vectorRaw Γ C T p v) := by rfl

def signed_sym (C : Clover Γ) (T : VertexTangents Γ) (p : Params) (v : V) :=
  signed_sym_generic (basis E) (scalarRaw Γ C T p v) (vectorRaw Γ C T p v) p.alpha
    (by by_cases hp : p.brown <;> simp [Params.alpha,hp])


theorem native_sym (C : Clover Γ) (T : VertexTangents Γ) (p : Params) (v : V) :
    (signed Γ C T p v).backward=(signed Γ C T p v).forward :=
  (signed_eq_M Γ C T p v).symm ▸ signed_sym Γ C T p v

theorem compressed_sym {H G I K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {b : HilbertBasis I ℂ H} (bg : HilbertBasis K ℂ G)
    (J : spinCore bg→ₗ[ℂ] spinCore b) (P : spinCore b→ₗ[ℂ] spinCore bg)
    (hJP : ∀ x y,inner ℂ (J x : H) y.val=inner ℂ x.val (P y : G)) (W : Word b)
    (hW : W.backward=W.forward) :
    (gaussWord bg J P hJP W).backward=(gaussWord bg J P hJP W).forward := by
  simp only [gaussWord,hW]

def gaussSigned_sym (C : Clover Γ) (T : VertexTangents Γ) (p : Params) (v : V) :=
  compressed_sym (gaussBasis Γ) (J Γ) (P Γ) (J_P_adjoint Γ)
    (signed Γ C T p v) (native_sym Γ C T p v)


def gaussian (p : Params) : Params := {p with brown:=false}
def brown (p : Params) : Params := {p with brown:=true}

theorem gaussian_raw_eq (C : Clover Γ) (T : VertexTangents Γ) (p : Params) (v : V) :
    signed Γ C T (gaussian p) v = hllMMinus 0 (scalarRaw Γ C T p v) (vectorRaw Γ C T p v) := by rfl

theorem brown_raw_eq (C : Clover Γ) (T : VertexTangents Γ) (p : Params) (v : V) :
    signed Γ C T (brown p) v = hllMMinus 1 (scalarRaw Γ C T p v) (vectorRaw Γ C T p v) := by rfl

def raw_subtract (C : Clover Γ) (T : VertexTangents Γ) (p : Params) (v : V)
    (x : preCore (E:=E)) :=
  subtract_generic (basis E) (scalarRaw Γ C T p v) (vectorRaw Γ C T p v) x

theorem vec_square_eq (C : Clover Γ) (T : VertexTangents Γ) (p : Params) (v : V) :
    vectorSquare Γ C T p v=
      HLLNativeFiniteWords.scale (1/4) (sumW (fun a : Fin 3=>comp (adj (vectorRaw Γ C T p v a)) (vectorRaw Γ C T p v a))) := rfl

attribute [local irreducible] signed scalarRaw vectorRaw vectorSquare

theorem native_subtract (C : Clover Γ) (T : VertexTangents Γ) (p : Params) (v : V)
    (x : preCore (E:=E)) :
    (signed Γ C T (gaussian p) v).forward x-(signed Γ C T (brown p) v).forward x =
      (vectorSquare Γ C T p v).forward x := by
  rw [gaussian_raw_eq Γ C T p v,brown_raw_eq Γ C T p v,vec_square_eq Γ C T p v]
  exact raw_subtract Γ C T p v x

theorem compressed_subtract {H G I K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {b : HilbertBasis I ℂ H} (bg : HilbertBasis K ℂ G)
    (J : spinCore bg→ₗ[ℂ] spinCore b) (P : spinCore b→ₗ[ℂ] spinCore bg)
    (hJP : ∀ x y,inner ℂ (J x : H) y.val=inner ℂ x.val (P y : G)) (A B Y : Word b)
    (h : ∀ x,A.forward x-B.forward x=Y.forward x) (z : spinCore bg) :
    (gaussWord bg J P hJP A).forward z-(gaussWord bg J P hJP B).forward z=
      (gaussWord bg J P hJP Y).forward z := by
  change P (A.forward (J z))-P (B.forward (J z))=P (Y.forward (J z))
  rw [←map_sub,h]

def gauss_subtract (C : Clover Γ) (T : VertexTangents Γ) (p : Params) (v : V)
    (x : invariantCore Γ) :=
  compressed_subtract (gaussBasis Γ) (J Γ) (P Γ) (J_P_adjoint Γ)
    (signed Γ C T (gaussian p) v) (signed Γ C T (brown p) v) (vectorSquare Γ C T p v)
    (native_subtract Γ C T p v) x

#print axioms gauss_subtract
#print axioms gaussSigned_sym
end
end LQG.Canonical.HLLActualJointVectorSubtract
