import LQG.SpinFoam.ChartIntegral
import LQG.SpinFoam.SimplexKernel
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Group.Matrix

/-! A gauge-fixed coherent EPRL vertex, distinguishing the proved inner
absolute convergence from the as-yet external four-frame Haar estimate.
No Bochner integral's default zero is allowed as a convergence certificate. -/
namespace LQG.SpinFoam
open MeasureTheory Complex
open scoped BigOperators
noncomputable section

/-- In Barrett et al. (2009), c_ab = sqrt(k²+p²)/[π(k-ip)], p=γk, k>0.
After cancellation only γ remains; this formula chooses its continuous k↓0 extension. -/
def coherentPhase (γ : ℝ) : ℂ :=
  ((1:ℂ) + (γ:ℂ)*I) / ((Real.pi * Real.sqrt (1 + γ^2) : ℝ) : ℂ)

theorem coherentPhase_norm (γ : ℝ) : ‖coherentPhase γ‖ = Real.pi⁻¹ := by
  have hp : 0 < 1+γ^2 := by positivity
  unfold coherentPhase
  change ‖(((1:ℝ):ℂ) + (γ:ℂ)*I) / ((Real.pi * Real.sqrt (1 + γ^2) : ℝ) : ℂ)‖ = _
  rw [norm_div,norm_add_mul_I,norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos Real.pi_pos
    (Real.sqrt_pos.mpr hp))]
  norm_num
  field_simp

structure Boundary where
  twoSpin : Face → ℕ
  source : Face → Spinor
  sink : Face → Spinor
  source_norm : ∀ f, sizeSq (source f) = 1
  sink_norm : ∀ f, sizeSq (sink f) = 1

/-- The fourth index is fixed: five tetrahedra but only four integrations.
Index convention: fixed tet = 4, the four remaining tets are 0,1,2,3. -/
def fixLast (G : Fin 4 → Frame) : Tet → Frame := Fin.lastCases 1 G
theorem gaugeFixed (G : Fin 4 → Frame) : fixLast G (Fin.last 4) = 1 := Fin.lastCases_last

def weightedFace (γ : ℝ) (D : Boundary) (G : Fin 4 → Frame) (f : Face) (u : ℂ) : ℂ :=
  (coherentPhase γ * ((D.twoSpin f : ℂ) + 1)) *
    chartDensity γ (D.twoSpin f) (fixLast G f.val.1) (fixLast G f.val.2) (D.source f) (D.sink f) u

theorem weightedFace_integrable (γ : ℝ) (D : Boundary) (G : Fin 4 → Frame) (f : Face) :
    Integrable (weightedFace γ D G f) :=
  (propagator_absolutely_integrable γ _ _ _ (D.source_norm f) (D.sink_norm f)).const_mul _

def propagator (γ : ℝ) (D : Boundary) (G : Fin 4 → Frame) (f : Face) : ℂ :=
  ∫ u : ℂ, weightedFace γ D G f u

theorem fixedFrameJoint_integrable (γ : ℝ) (D : Boundary) (G : Fin 4 → Frame) :
    Integrable (fun z : Face → ℂ => ∏ f, weightedFace γ D G f (z f)) :=
  Integrable.fintype_prod (weightedFace_integrable γ D G)

theorem integrate_ten_spinors (γ : ℝ) (D : Boundary) (G : Fin 4 → Frame) :
    (∫ z : Face → ℂ, ∏ f, weightedFace γ D G f (z f)) = ∏ f, propagator γ D G f :=
  integral_fintype_prod_volume_eq_prod _

local instance : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℂ) :=
  inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℂ))
local instance : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
local instance : LocallyCompactSpace Frame :=
  Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace
local instance : MeasurableSpace Frame := borel Frame
local instance : BorelSpace Frame := ⟨rfl⟩
local instance : T2Space Frame := Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.t2Space
local instance : SecondCountableTopology Frame :=
  Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.secondCountableTopology

/-- Product of four Haar measures after gauge fixing. Overall Haar normalization
is the one chosen by Mathlib, not a fitted prefactor or a probability measure. -/
def gaugeHaar : Measure (Fin 4 → Frame) := Measure.pi (fun _ => (Measure.haar : Measure Frame))

def converges (γ : ℝ) (D : Boundary) : Prop :=
  Integrable (fun G : Fin 4 → Frame => ∏ f, propagator γ D G f) gaugeHaar

/-- Sign exponent χ is determined by ordering/crossing convention of boundary lines;
it is passed separately. The noncompact integrability requirement is explicit. -/
def vertexAmplitude (γ : ℝ) (D : Boundary) (crossings : ℕ) (_h : converges γ D) : ℂ :=
  (-1)^crossings * ∫ G : Fin 4 → Frame, ∏ f, propagator γ D G f ∂gaugeHaar

#print axioms coherentPhase_norm
#print axioms fixedFrameJoint_integrable
#print axioms integrate_ten_spinors
#print axioms vertexAmplitude
end
end LQG.SpinFoam
