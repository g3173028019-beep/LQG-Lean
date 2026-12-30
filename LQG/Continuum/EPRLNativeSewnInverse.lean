import LQG.Continuum.EPRLNativeSewnFixedArea

/-! Instantiate the fixed-area inverse endpoint with the actual
24-flag sewn Q and actual 15-rod sewn J. Every local spin row is the
literal native Heron differential, not an assumed physical pin map.
The remaining local shapes and original Schur kernel/phase derivative
are the inputs from the native physical chart construction. -/
namespace LQG.Continuum.EPRLNativeSewnIncidence
noncomputable section
open EPRLNativeFixedAreaInverse EPRLNativeAreaJacobian EPRLBulkGeometricPencil Matrix Finset
open scoped Matrix BigOperators ComplexConjugate Matrix.Norms.Operator
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

def localOrder (f:Fin 24) : List Nat := certificates[f.val]!.1
def localDenom (f:Fin 24) (i:Fin 10) : ℝ :=
  1296*Real.sqrt (let (a,b,c):=tr[i.val]!
    heronRad (nativeSquaredR (localOrder f) a b) (nativeSquaredR (localOrder f) a c)
      (nativeSquaredR (localOrder f) b c))
def localHeron (f:Fin 24) (p:Selected) (i:Fin 10) : ℂ :=
  ((areaMatrixR (localOrder f)).map Complex.ofReal *ᵥ p) i/(localDenom f i:ℂ)

def nativeLocalMetric (S:Fin 24→Selected→(Fin 5×Fin 5)→ℂ) (f:Fin 24) (p:Selected) : LocalVector :=
  Sum.elim (localHeron f p) (S f p)

/-- Every local physical spin readout is the actual derivative of
its original native Heron area, not a substituted area model. -/
theorem native_local_real_Heron (f:Fin 24) (p:Fin 10→ℝ) (i:Fin 10) :
    HasDerivAt (nativeAreaCurve (localOrder f) i p)
      (localHeron f (fun j=>(p j:ℂ)) i).re 0 := by
  have hc:(localOrder f,certificates[f.val]!.2)∈certificates := by
    have h:∀ f:Fin 24, (localOrder f,certificates[f.val]!.2)∈certificates := by decide +kernel
    exact h f
  have hd:=actual_native_area_differential (localOrder f) _ hc i p
  have he:(((areaMatrixR (localOrder f)).map Complex.ofReal *ᵥ (fun j=>(p j:ℂ))) i)=
      (((areaMatrixR (localOrder f))*ᵥp) i:ℝ) := by
    simp [Matrix.mulVec,dotProduct,←Complex.ofReal_mul,←Complex.ofReal_sum]
  have he' : localHeron f (fun j=>(p j:ℂ)) i =
      (((areaMatrixR (localOrder f)*ᵥp) i/localDenom f i:ℝ):ℂ) := by
    unfold localHeron
    rw [he,Complex.ofReal_div]
  rw [he',Complex.ofReal_re]
  exact hd

theorem native_local_chosen_Heron (S:Fin 24→Selected→(Fin 5×Fin 5)→ℂ) :
    ∀ p i,nativeLocalMetric S 0 p (.inl i)=chosenHeronLocal p i := by
  intro p i
  rfl

theorem native_local_metric_zero (S:Fin 24→Selected→(Fin 5×Fin 5)→ℂ)
    (hS:∀ f,S f 0=0) : ∀ f,nativeLocalMetric S f 0=0 := by
  intro f
  funext i
  cases i with
  | inl j=>simp [nativeLocalMetric,localHeron]
  | inr j=>change S f 0 j=0;rw [hS];rfl

theorem continuous_basePhase (b:ℕ) : Continuous (fun q:Torus=>basePhase q b) := by
  unfold basePhase
  apply continuous_finsetProd _
  intro i _
  split
  · exact continuous_subtype_val.comp (continuous_apply i)
  · exact continuous_const

theorem continuous_pullback (f:Fin 24) : Continuous (fun q:Torus=>pullback q f) := by
  apply continuous_matrix
  intro i j
  unfold pullback
  split
  · exact continuous_basePhase _
  · exact continuous_const

theorem continuous_sewn (Q:Fin 24→LocalQ) : Continuous (fun q:Torus=>sewnHessian q Q) := by
  unfold sewnHessian
  apply continuous_finsetSum _
  intro f _
  exact ((continuous_pullback f).matrix_conjTranspose.matrix_mul continuous_const).matrix_mul (continuous_pullback f)

/-- Actual 24-vertex sewn fixed-area inverse on the original physical
350 slots. The ten fixed-area and five optical rod coordinates, all
Bloch phases, exact physical pinned readout, full global nullspace
assembly and compact uniform inverse are constructed here from the
local metric chart and local Schur matrices. -/
theorem native_sewn_uniform_fixedArea_inverse (gamma:ℝ) (hg:gamma≠0)
    (Q:Fin 24→LocalQ) (S:Fin 24→Selected→(Fin 5×Fin 5)→ℂ)
    (hS:∀ f,S f 0=0)
    (localNonnegative:∀ f u,0≤localLoss (Q f) u)
    (localKernel:∀ f u,localLoss (Q f) u=0→∃ x,u=nativeLocalMetric S f x)
    (tetraInjective:∀ q x i j t u,sharedRod i j t u→
      tetraLocalReadout q (localReadoutArray (nativeLocalMetric S) x) t=
      tetraLocalReadout q (localReadoutArray (nativeLocalMetric S) x) u→
      x i/basePhase q (tetBase t)=x j/basePhase q (tetBase u))
    (geometricRow:∀ q x,restrict (sewnHessian q Q*ᵥactualSewnMetric q (nativeLocalMetric S) 0 x)=
      (Complex.I*(gamma:ℂ))•actualSource q x) :
    (∀ q,IsUnit (restrictHessian (sewnHessian q Q))) ∧
      ∃ C:ℝ,0<C ∧ ∀ q,‖(restrictHessian (sewnHessian q Q))⁻¹‖≤C := by
  exact actual_full_to_fixed_area_uniform_inverse gamma hg (fun q=>sewnHessian q Q)
    (fun q=>actualSewnMetric q (nativeLocalMetric S)) (continuous_sewn Q)
    (fun q z=>actual_sewn_full_loss q Q (nativeLocalMetric S) z localNonnegative localKernel (tetraInjective q))
    (fun q=>actual_sewn_pin_readout q (nativeLocalMetric S) (native_local_chosen_Heron S))
    geometricRow (fun q=>actual_sewn_metric_zero q _ (native_local_metric_zero S hS))

#print axioms native_local_real_Heron
#print axioms continuous_sewn
#print axioms native_sewn_uniform_fixedArea_inverse
end
end LQG.Continuum.EPRLNativeSewnIncidence
