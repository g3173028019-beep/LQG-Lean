import LQG.Geometry.SignedReggeDistribution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Paper 28's actual action/Hessian symmetry step. The local
Palatini+GHY integration formula is an explicitly named standard
single-cell input; joint-angle/area terms are separately constructed.
This module derives the mixed derivative exchange for the original
signed Regge tensor, not a scalar residual guessed from mesh lengths. -/
namespace LQG.Geometry.SignedReggeDistribution
open LQG.Geometry.FourDimensionalMetricJet LQG.Geometry.ReggeFaceTraction
open MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section

def cellAction (K : Cell) : ℝ :=
  ∫ x in K.Ω, ricciScalarField K.metric K.inv x*density (asMatrix (K.metric x))

def faceAction (F : Face) : ℝ :=
  ∫ y in F.Ω, 2*F.eps*
    (meanCurvature F.minus F.minusInv (F.chart y) F.conormal F.tangent-
      meanCurvature F.plus F.plusInv (F.chart y) F.conormal F.tangent)*
        density (induced (F.minus (F.chart y)) F.tangent)

def hingeAction (H : Hinge) : ℝ :=
  ∫ y in H.Ω, 2*deficit H.fan (H.chart y)*
    density (hingeInduced (H.metric (H.chart y)) H.tangent)

abbrev Param := ℝ×ℝ
structure ReggeFamily where
  cells : Param→List Cell
  faces : Param→List Face
  hinges : Param→List Hinge

def bulkFaceAction (F : ReggeFamily) (p : Param) : ℝ :=
  ((F.cells p).map cellAction).sum+((F.faces p).map faceAction).sum
def jointAction (F : ReggeFamily) (p : Param) : ℝ :=
  ((F.hinges p).map hingeAction).sum
def actualAction (F : ReggeFamily) (p : Param) : ℝ :=
  bulkFaceAction F p+jointAction F p
def actualWeak (F : ReggeFamily) (p : Param) (σ : Point→Mat) : ℝ :=
  weakEinstein (F.cells p) (F.faces p) (F.hinges p) σ

def weakBulkFace (F : ReggeFamily) (p : Param) (σ : Point→Mat) : ℝ :=
  ((F.cells p).map (fun K=>cellTerm K σ)).sum+((F.faces p).map (fun G=>faceTerm G σ)).sum
def weakJoint (F : ReggeFamily) (p : Param) (σ : Point→Mat) : ℝ :=
  ((F.hinges p).map (fun H=>hingeTerm H σ)).sum

/-- The standard local Palatini+GHY formula gives bulk+face plus
outward conormal term; the actual signed joint contributes its
negative. Their exact assembly gives negative action derivative =
full actual weak Einstein tensor on this direction and this mesh. -/
theorem actual_variation_assembly (F : ReggeFamily) (p u : Param) (σ : Point→Mat)
    (dBF dJ : Param→L[ℝ] ℝ) (edge : ℝ)
    (hBF : HasFDerivAt (bulkFaceAction F) dBF p)
    (hJ : HasFDerivAt (jointAction F) dJ p)
    (hPalatini : -dBF u=weakBulkFace F p σ+edge)
    (hJoint : -dJ u=weakJoint F p σ-edge) :
    actualWeak F p σ = -(fderiv ℝ (actualAction F) p u) := by
  have h : HasFDerivAt (actualAction F) (dBF+dJ) p := hBF.add hJ
  rw [h.fderiv]
  change weakBulkFace F p σ+weakJoint F p σ=-(dBF u+dJ u)
  linarith

theorem actual_directional_hessian (F : ReggeFamily) (p u v : Param)
    (h : ContDiffAt ℝ 2 (actualAction F) p) :
    fderiv ℝ (fun z=>fderiv ℝ (actualAction F) z v) p u =
      fderiv ℝ (fun z=>fderiv ℝ (actualAction F) z u) p v := by
  have hD : DifferentiableAt ℝ (fderiv ℝ (actualAction F)) p :=
    (h.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have hess (w w' : Param) :
      fderiv ℝ (fun z=>fderiv ℝ (actualAction F) z w') p w =
        fderiv ℝ (fderiv ℝ (actualAction F)) p w w' := by
    have hd := hD.hasFDerivAt.clm_apply (hasFDerivAt_const w' p)
    rw [hd.fderiv]
    simp
  rw [hess,hess]
  exact h.isSymmSndFDerivAt (by simp) u v

/-- Paper 28 Eq.(symmetry): the derivative of the actual weak Einstein
distribution against a fixed smooth test exchanges the two directions
of the actual action Hessian. The neighborhood premises are the
single-cell Palatini+GHY and real joint variation data, not the
mixed identity to be proved. -/
theorem actual_hessian_swap (F : ReggeFamily) (p u v : Param) (e σ : Point→Mat)
    (hA : ContDiffAt ℝ 2 (actualAction F) p)
    (dBF dJ : Param→Param→L[ℝ] ℝ) (edgeU edgeV : Param→ℝ)
    (hBF : ∀ᶠ z in 𝓝 p, HasFDerivAt (bulkFaceAction F) (dBF z) z)
    (hJ : ∀ᶠ z in 𝓝 p, HasFDerivAt (jointAction F) (dJ z) z)
    (hPU : ∀ᶠ z in 𝓝 p, -(dBF z) u=weakBulkFace F z e+edgeU z)
    (hPV : ∀ᶠ z in 𝓝 p, -(dBF z) v=weakBulkFace F z σ+edgeV z)
    (hJU : ∀ᶠ z in 𝓝 p, -(dJ z) u=weakJoint F z e-edgeU z)
    (hJV : ∀ᶠ z in 𝓝 p, -(dJ z) v=weakJoint F z σ-edgeV z) :
    fderiv ℝ (fun z=>actualWeak F z σ) p u =
      fderiv ℝ (fun z=>actualWeak F z e) p v := by
  have hu : (fun z=>actualWeak F z e)=ᶠ[𝓝 p]
      (fun z=> -(fderiv ℝ (actualAction F) z u)) := by
    filter_upwards [hBF,hJ,hPU,hJU] with z h1 h2 h3 h4
    exact actual_variation_assembly F z u e (dBF z) (dJ z) (edgeU z) h1 h2 h3 h4
  have hv : (fun z=>actualWeak F z σ)=ᶠ[𝓝 p]
      (fun z=> -(fderiv ℝ (actualAction F) z v)) := by
    filter_upwards [hBF,hJ,hPV,hJV] with z h1 h2 h3 h4
    exact actual_variation_assembly F z v σ (dBF z) (dJ z) (edgeV z) h1 h2 h3 h4
  rw [hu.fderiv_eq,hv.fderiv_eq]
  change (fderiv ℝ (-(fun z=>fderiv ℝ (actualAction F) z v)) p) u =
    (fderiv ℝ (-(fun z=>fderiv ℝ (actualAction F) z u)) p) v
  rw [fderiv_neg,fderiv_neg]
  change -(fderiv ℝ (fun z=>fderiv ℝ (actualAction F) z v) p u) =
    -(fderiv ℝ (fun z=>fderiv ℝ (actualAction F) z u) p v)
  rw [actual_directional_hessian F p u v hA]

#print axioms actual_variation_assembly
#print axioms actual_directional_hessian
#print axioms actual_hessian_swap
end
end LQG.Geometry.SignedReggeDistribution
