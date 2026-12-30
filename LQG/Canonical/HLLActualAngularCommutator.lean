import LQG.Canonical.HLLActualSourceAngular
import LQG.Canonical.HLLActualHaarHolonomyNorm
import Mathlib.Analysis.Calculus.Deriv.Star

/-! Full normalized Haar finite-span angular commutator, including the
actual magnetic transpose convention and the reversed holonomy entries.
Both operators in the commutator are the original physical words. -/
namespace LQG.Canonical.HLLActualAngularCommutator
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.Kinematics.Graph.Spin.PW
open LQG.Kinematics.ALStarVolume LQG.Kinematics.Graph.SpinAxis LQG.Kinematics.Graph.SpinDiff
open LQG.Kinematics.Graph.VectorFlux LQG.Geometry.ActualAL LQG.Geometry.PauliGrasp
open LQG.Geometry.SpinParity
open HLLActualSourceAngular HLLActualHaarFluxInsertion HLLActualHaarHolonomyWord
open HLLActualGaussSpinCore HLLActualGaugeHolonomyCovariance HLLActualHaarHolonomyNorm
open ReducedDustSpinCore HLLNativeFiniteWords
open Matrix MeasureTheory
noncomputable section
variable {E : Type} [Fintype E] [LinearOrder E]

theorem core_source_tangent (e : E) (axis : Axis) (x : preCore (E:=E)) (u : E→SU2) :
    HasDerivAt (fun τ=>reprCore x (evolve .source (direction (axisDir axis)) e τ u))
      (Complex.I * reprCore (angularMap e axis x) u) 0 := by
  let S : Submodule ℂ (preCore (E:=E)) := {
    carrier := {x | ∀ u : E→SU2, HasDerivAt
      (fun τ=>reprCore x (evolve .source (direction (axisDir axis)) e τ u))
      (Complex.I*reprCore (angularMap e axis x) u) 0}
    zero_mem' := by intro u; simpa using hasDerivAt_const (0:ℝ) (0:ℂ)
    add_mem' := by
      intro x y hx hy u
      have hh := (hx u).fun_add (hy u)
      simpa only [map_add,ContinuousMap.add_apply,mul_add] using hh
    smul_mem' := by
      intro c x hx u
      convert (hx u).fun_const_smul c using 1
      · simp only [map_smul,ContinuousMap.smul_apply]
      · simp [smul_eq_mul,mul_left_comm]
  }
  have hs : ⊤≤S := by
    rw [←(spinBasis (basis E)).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩ u
    obtain ⟨⟨n,t,a⟩,rfl⟩ := (labelEquiv E).surjective s
    change HasDerivAt (fun τ=>wave n t a (evolve .source (direction (axisDir axis)) e τ u))
      (Complex.I*reprCore (angularMap e axis (rawCore n t a)) u) 0
    rw [angularMap_raw]
    simpa only [angularColumn,map_sum,map_smul,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,wave] using
      wave_source_tangent n t a e axis u
  exact (hs (show x∈(⊤:Submodule ℂ (preCore (E:=E))) from trivial) : x∈S) u

theorem source_derivative (e : E) (axis : Axis) (x : preCore (E:=E)) (u : E→SU2) :
    X .source (direction (axisDir axis)) e (reprCore x) u =
      Complex.I*reprCore (angularMap e axis x) u :=
  (core_source_tangent e axis x u).deriv

def angularSign : Axis→ℂ | .x=>1 | .y=> -1 | .z=>1

theorem angularSign_norm (a : Axis) : ‖angularSign a‖ = 1 := by
  cases a <;> norm_num [angularSign]

theorem magnetic_transpose_entry (n : E→ℕ) (e : E) (axis : Axis) (a b : SpinBasis n) :
    angularSign axis * geomLegs n e axis a b=geomLegs n e axis b a := by
  have hh := congrArg (fun M : Matrix (SpinBasis n) (SpinBasis n) ℂ => M b a) (legs_herm n e axis)
  change star (geomLegs n e axis a b)=geomLegs n e axis b a at hh
  rw [←hh]
  cases axis with
  | x =>
    have h := congrArg (fun M : Matrix (SpinBasis n) (SpinBasis n) ℂ=>M a b) (geom_x n e)
    simpa [angularSign,LQG.Geometry.ALFinite.cjM] using h.symm
  | y =>
    have h := congrArg (fun M : Matrix (SpinBasis n) (SpinBasis n) ℂ=>M a b) (geom_y n e)
    simpa [angularSign,LQG.Geometry.ALFinite.cjM] using h.symm
  | z =>
    have h := congrArg (fun M : Matrix (SpinBasis n) (SpinBasis n) ℂ=>M a b) (geom_z n e)
    simpa [angularSign,LQG.Geometry.ALFinite.cjM] using h.symm

def fluxMap (e : E) (a : Axis) : preCore (E:=E)→ₗ[ℂ] preCore (E:=E) :=
  angularSign a • angularMap e a

theorem fluxMap_raw (n : E→ℕ) (t a : SpinBasis n) (e : E) (axis : Axis) :
    fluxMap e axis (rawCore n t a) = ∑ b : SpinBasis n,geomLegs n e axis b a • rawCore n t b := by
  simp only [fluxMap,LinearMap.smul_apply,angularMap_raw,angularColumn,Finset.smul_sum,smul_smul,
    magnetic_transpose_entry]

def insertionCM (e f : E) (axis : Axis) (i j : Fin 2) : C(E→SU2,ℂ) :=
  if f=e then ∑ k : Fin 2, generator (direction (axisDir axis)) i k • edgeEntry E f k j else 0

theorem insertionCM_value (e f : E) (axis : Axis) (i j : Fin 2) (u : E→SU2) :
    insertionCM e f axis i j u =
      if f=e then insertion .source (direction (axisDir axis)) (u f) i j else 0 := by
  by_cases h:f=e <;> simp [insertionCM,h,insertion,Matrix.mul_apply,smul_eq_mul] <;> rfl

def insertionConstant (axis : Axis) : ℝ := ∑ k : Fin 2, ∑ l : Fin 2, ‖generator (direction (axisDir axis)) k l‖

theorem insertionCM_bound (e f : E) (axis : Axis) (i j : Fin 2) (u : E→SU2) :
    ‖insertionCM e f axis i j u‖ ≤ insertionConstant axis := by
  rw [insertionCM_value]
  split
  · exact insertion_bound .source (direction (axisDir axis)) _ i j
  · simp [insertionConstant]; positivity

theorem angular_comm_repr (e f : E) (axis : Axis) (i j : Fin 2) (x : preCore (E:=E)) :
    reprCore (angularMap e axis ((entryWord f i j).forward x) -
      (entryWord f i j).forward (angularMap e axis x)) =
      (-Complex.I) • (insertionCM e f axis i j * reprCore x) := by
  ext u
  have hd : Dom .source (direction (axisDir axis)) e (reprCore x) :=
    fun a=>(core_source_tangent e axis x a).differentiableAt
  have h := matrix_commutator .source (direction (axisDir axis)) e f i j hd u
  change X .source (direction (axisDir axis)) e (edgeEntry E f i j*reprCore x) u -
    edgeEntry E f i j u * X .source (direction (axisDir axis)) e (reprCore x) u =
    (if f=e then insertion .source (direction (axisDir axis)) (u f) i j else 0)*reprCore x u at h
  have he : (⇑(edgeEntry E f i j) * ⇑(reprCore x) : (E→SU2)→ℂ) =
      ⇑(reprCore ((entryWord f i j).forward x)) := by
    rw [actual_repr_product]
    rfl
  rw [he,source_derivative e axis ((entryWord f i j).forward x),
    source_derivative e axis x,←insertionCM_value e f axis i j u] at h
  simp only [map_sub,ContinuousMap.sub_apply,actual_repr_product,ContinuousMap.mul_apply,
    ContinuousMap.smul_apply,smul_eq_mul]
  have hh := congrArg (fun z : ℂ => -Complex.I*z) h
  calc
    _=(-Complex.I)*(Complex.I*reprCore (angularMap e axis ((entryWord f i j).forward x)) u-
        (edgeEntry E f i j) u*(Complex.I*reprCore (angularMap e axis x) u)) := by
      ring_nf
      rw [Complex.I_sq]
      ring
    _=_ := hh

theorem actual_angular_comm_norm (e f : E) (axis : Axis) (i j : Fin 2) (x : preCore (E:=E)) :
    ‖(angularMap e axis ((entryWord f i j).forward x) -
      (entryWord f i j).forward (angularMap e axis x) : preCore (E:=E)).val‖ ≤ 
      insertionConstant axis*‖x.val‖ := by
  rw [←reprCore_embed (angularMap e axis ((entryWord f i j).forward x) -
      (entryWord f i j).forward (angularMap e axis x)),angular_comm_repr,map_smul,norm_smul,
    norm_neg,Complex.norm_I,one_mul,←reprCore_embed x]
  exact multiplier_bound _ _ _ (insertionCM_bound e f axis i j)

theorem actual_flux_comm_norm (e f : E) (axis : Axis) (i j : Fin 2) (x : preCore (E:=E)) :
    ‖(fluxMap e axis ((entryWord f i j).forward x) -
      (entryWord f i j).forward (fluxMap e axis x) : preCore (E:=E)).val‖ ≤ 
      insertionConstant axis*‖x.val‖ := by
  change ‖(angularSign axis • angularMap e axis ((entryWord f i j).forward x) -
      (entryWord f i j).forward (angularSign axis • angularMap e axis x) : preCore (E:=E)).val‖ ≤ _
  rw [map_smul,←smul_sub,Submodule.coe_smul,norm_smul,angularSign_norm,one_mul]
  exact actual_angular_comm_norm e f axis i j x

#print axioms core_source_tangent
#print axioms fluxMap_raw
#print axioms actual_flux_comm_norm
end
end LQG.Canonical.HLLActualAngularCommutator
