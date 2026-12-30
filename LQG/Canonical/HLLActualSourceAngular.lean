import LQG.Canonical.HLLActualHaarFluxInsertion
import LQG.Canonical.HLLActualALVolumeWord
import LQG.Geometry.FiniteLegLift

/-! Literal actual angular generator on normalized Haar finite
Peter–Weyl vectors. The wavefunction source derivative is the transpose
of the magnetic ket generator; we keep this transpose explicitly.
No assumed source-action interface or independent recoupling model. -/
namespace LQG.Canonical.HLLActualSourceAngular
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.Kinematics.Graph.Spin.PW
open LQG.Kinematics.ALStarVolume
open LQG.Kinematics.Graph.SpinDiff LQG.Kinematics.Graph.SpinAxis
open LQG.Kinematics.Graph.VectorFlux
open LQG.Geometry.ActualAL LQG.Geometry.FiniteLegLift LQG.Geometry.SpinParity
open LQG.Geometry.PauliGrasp
open HLLActualHaarFluxInsertion HLLActualHaarHolonomyWord HLLActualGaussSpinCore
open HLLActualGaugeHolonomyCovariance ReducedDustSpinCore
open Matrix Finset MeasureTheory
noncomputable section
variable {E : Type} [Fintype E] [LinearOrder E]

def axisDir (a : Axis) : Cartesian :=
  match a with
  | .x=>.x
  | .y=>.y
  | .z=>.z

theorem localSpin_cart (n : ℕ) (a : Axis) : localSpin n a=J n (axisDir a) := by
  cases a <;> rfl

def rawCore (n : E→ℕ) (t a : SpinBasis n) : preCore (E:=E) :=
  spinBasis (basis E) (label E ⟨n,t,a⟩)

def wave (n : E→ℕ) (t a : SpinBasis n) : C(E→SU2,ℂ) :=
  reprCore (rawCore n t a)

theorem wave_formula (n : E→ℕ) (t a : SpinBasis n) (u : E→SU2) :
    wave n t a u = PW.scale E (label E ⟨n,t,a⟩) * ∏ e, D (n e) (u e) (a e) (t e) := by
  unfold wave rawCore reprCore
  rw [Module.Basis.constr_basis]
  rfl

theorem scale_source_independent (n : E→ℕ) (t a b : SpinBasis n) :
    PW.scale E (label E ⟨n,t,a⟩)=PW.scale E (label E ⟨n,t,b⟩) := rfl

theorem product_update (n : E→ℕ) (t a : SpinBasis n) (e : E) (c : Fin (n e+1)) (u : E→SU2) :
    (∏ j, D (n j) (u j) (Function.update a e c j) (t j)) =
      (∏ j∈univ.erase e, D (n j) (u j) (a j) (t j))*D (n e) (u e) c (t e) := by
  let F : E→ℂ := fun j=>D (n j) (u j) (Function.update a e c j) (t j)
  change (∏ j,F j)=_
  calc
    _=(∏ j∈univ.erase e,F j)*F e := (Finset.prod_erase_mul _ _ (Finset.mem_univ e)).symm
    _=_ := by
      have h₁ : F e=D (n e) (u e) c (t e) := by simp [F]
      have h₂ : (∏ j∈univ.erase e,F j)=∏ j∈univ.erase e,D (n j) (u j) (a j) (t j) := by
        apply Finset.prod_congr rfl
        intro j hj
        dsimp [F]
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [h₁,h₂]

set_option maxHeartbeats 320000 in
theorem wave_source_tangent (n : E→ℕ) (t a : SpinBasis n)
    (e : E) (axis : Axis) (u : E→SU2) :
    HasDerivAt (fun τ => wave n t a (evolve .source (direction (axisDir axis)) e τ u))
      (Complex.I * ∑ b : SpinBasis n,geomLegs n e axis a b*wave n t b u) 0 := by
  let k := PW.scale E (label E ⟨n,t,a⟩)
  let f (j : E) (τ : ℝ) := D (n j) (evolve .source (direction (axisDir axis)) e τ u j) (a j) (t j)
  let df (j : E) := if j=e then
    ((Complex.I • localSpin (n j) axis)*D (n j) (u j)) (a j) (t j) else 0
  have h (j : E) : HasDerivAt (f j) (df j) 0 := by
    by_cases hj:j=e
    · subst j
      simpa [f,df,evolve,localSpin_cart] using
        D_kick_source (n e) (axisDir axis) (u e) (a e) (t e)
    · simpa [f,df,evolve,hj] using hasDerivAt_const (0:ℝ) (D (n j) (u j) (a j) (t j))
  have hp := (HasDerivAt.fun_finsetProd (u:=univ)
    (f:=f) (f':=df) (fun j _ => h j)).const_mul k
  have heq : (fun τ => wave n t a (evolve .source (direction (axisDir axis)) e τ u)) =
      fun τ=>k*(∏ j,f j τ) := by
    funext τ
    exact wave_formula n t a _
  rw [heq]
  apply hp.congr_deriv
  have hprod (j : E) : f j 0=D (n j) (u j) (a j) (t j) := by
    simp [f,evolve_zero]
  simp only [smul_eq_mul,hprod]
  rw [sum_eq_single e]
  · simp only [df,ite_true,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
    simp only [geomLegs,LQG.Geometry.FiniteLegGauss.lifted,place,ite_mul,zero_mul]
    rw [fibre_sum]
    simp_rw [Function.update_self,wave_formula,←scale_source_independent n t a]
    simp only [k]
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [product_update n t a e c u]
    ac_rfl
  · intro j _ hj
    simp [df,hj]
  · simp

/-- Actual source angular derivative column, in the normalized Haar
finite span with the original magnetic index and exact source transpose. -/
def angularColumn (n : E→ℕ) (t a : SpinBasis n) (e : E) (axis : Axis) : preCore (E:=E) :=
  ∑ b : SpinBasis n,geomLegs n e axis a b • rawCore n t b

theorem raw_column_derivative (n : E→ℕ) (t a : SpinBasis n)
    (e : E) (axis : Axis) (u : E→SU2) :
    X .source (direction (axisDir axis)) e (wave n t a) u =
      Complex.I * reprCore (angularColumn n t a e axis) u := by
  rw [X,(wave_source_tangent n t a e axis u).deriv]
  simp [angularColumn,wave,smul_eq_mul,map_sum,map_smul]

def angularMap (e : E) (axis : Axis) : preCore (E:=E)→ₗ[ℂ] preCore (E:=E) :=
  (spinBasis (basis E)).constr ℂ (fun s =>
    let q := unlabel E s
    angularColumn q.1 q.2.1 q.2.2 e axis)

theorem angularMap_raw (n : E→ℕ) (t a : SpinBasis n) (e : E) (axis : Axis) :
    angularMap e axis (rawCore n t a)=angularColumn n t a e axis := by
  rw [angularMap,rawCore,Module.Basis.constr_basis]
  rw [show unlabel E (label E ⟨n,t,a⟩)=⟨n,t,a⟩ from (labelEquiv E).left_inv _]

#print axioms wave_source_tangent
#print axioms raw_column_derivative
#print axioms angularMap_raw
end
end LQG.Canonical.HLLActualSourceAngular
