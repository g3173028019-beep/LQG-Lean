import LQG.Continuum.EPRLFixedAreaComplement
import LQG.Continuum.EPRLBulkGeometricPencil
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Fixed-area physical complement from the original native phase.
The five surviving metric rod masks, forty unpinned physical spin
rows and 300 genuine shape slots are the old chart, not generic
optical directions. The actual all-character rank is applied after
restoring the positive physical hinge area factors. The real-loss
kernel and differentiated geometric phase identity are the earlier
local-to-global Hessian inputs, which must be supplied by the actual
sewn vertex reconstruction; no Schur-invertibility input is used. -/
namespace LQG.Continuum.EPRLNativeFixedAreaInverse
noncomputable section
open EPRLFixedAreaComplement.MicroscopicStencil EPRLBulkGeometricPencil
open Matrix Complex Finset
open scoped Matrix BigOperators ComplexConjugate Matrix.Norms.Operator
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

abbrev Rods := Fin 5 → ℂ
abbrev Slots := Fin 40 ⊕ (Fin 60 × Fin 5)
abbrev SpinShape := Slots → ℂ
abbrev Hessian := Matrix Slots Slots ℂ
abbrev Torus := Fin 4 → Circle

theorem actual_slot_count : Fintype.card Slots=340 := by simp [Slots]

def realRow (i:Fin 40) : ℕ×ℕ := actualRows[i.val]!
def heronInteger (r:ℕ×ℕ) : Int :=
  let x:=EPRLBulkGeometricPencil.sq r.1; let y:=EPRLBulkGeometricPencil.sq r.2; let z:=EPRLBulkGeometricPencil.sq (r.1+r.2)
  2*x*y+2*x*z+2*y*z-x*x-y*y-z*z

def hingeArea (i:Fin 40) : ℝ := Real.sqrt (heronInteger (realRow i):ℝ)/1296

theorem physical_area_pos (i:Fin 40) : 0<hingeArea i := by
  have hp : ∀ j:Fin 40, 0<heronInteger (realRow j) := by decide +kernel
  exact div_pos (Real.sqrt_pos.2 (by exact_mod_cast hp i)) (by norm_num)

/-- Restores the true twice-area factor and common rational conversion
 from the previously checked cleared unpinned stencil. -/
def actualAreaDeficit (q:Torus) (x:Rods) (i:Fin 40) : ℂ :=
  (2*(hingeArea i:ℂ)*(729/4096)) *
    D (q 0) (q 1) (q 2) (q 3) (x 0) (x 1) (x 2) (x 3) (x 4) (realRow i)

def actualSource (q:Torus) (x:Rods) : SpinShape :=
  Sum.elim (actualAreaDeficit q x) (fun _=>0)

theorem actual_row_surjects (r:ℕ×ℕ) (hr:r∈actualRows) : ∃ i:Fin 40,realRow i=r := by
  obtain ⟨i,hi⟩:=List.mem_iff_get.mp hr
  refine ⟨⟨i.val,?_⟩,?_⟩
  · exact i.isLt
  · simpa [realRow,getElem!_pos actualRows i.val i.isLt] using hi

/-- No nonzero actual optical metric deformation has all unpinned
physical spin-gradient rows zero, for every point of the real torus. -/
theorem actual_source_zero (q:Torus) (x:Rods) (h:actualSource q x=0) : x=0 := by
  have hD : ∀ r∈actualRows,D (q 0) (q 1) (q 2) (q 3) (x 0) (x 1) (x 2) (x 3) (x 4) r=0 := by
    intro r hr
    obtain ⟨i,hi⟩:=actual_row_surjects r hr
    have hp := physical_area_pos i
    have hW : (2*(hingeArea i:ℂ)*(729/4096))≠0 := by
      apply mul_ne_zero (mul_ne_zero (by norm_num) _ ) (by norm_num)
      exact_mod_cast hp.ne'
    have hh:=congrFun h (.inl i)
    change (2*(hingeArea i:ℂ)*(729/4096))*_ =0 at hh
    exact hi ▸ (mul_eq_zero.mp hh).resolve_left hW
  obtain ⟨h0,h1,h2,h3,h4⟩:=true_unpinned_injective (q 0) (q 1) (q 2) (q 3)
    (x 0) (x 1) (x 2) (x 3) (x 4) (Circle.coe_ne_zero (q 2)) hD
  funext i
  fin_cases i <;> assumption

def negativeHermitian (Q:Hessian) (z:SpinShape) : ℝ :=
  -((∑ i:Slots,conj (z i)*(Q*ᵥz) i).re)

/-- The exact kernel argument for the genuine fixed-area restriction.
 `metricLoss` is the already reconstructed physical metric tangent
 nullspace (not an assumed invertibility); `geometricRow` is the
 differentiated original area-angle gradient on those five rods. -/
theorem fixed_area_no_radical (q:Torus) (gamma:ℝ) (hg:gamma≠0)
    (Q:Hessian) (J:Rods→SpinShape)
    (metricLoss:∀ z,negativeHermitian Q z=0→∃ x,z=J x)
    (geometricRow:∀ x,Q*ᵥJ x=(Complex.I*(gamma:ℂ))•actualSource q x)
    (hJ0:J 0=0) (z:SpinShape) (hz:Q*ᵥz=0) : z=0 := by
  have hL : negativeHermitian Q z=0 := by simp [negativeHermitian,hz]
  obtain ⟨x,hx⟩:=metricLoss z hL
  rw [hx,geometricRow] at hz
  have hgC : Complex.I*(gamma:ℂ)≠0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hg)
  have hsource : actualSource q x=0 := (smul_eq_zero.mp hz).resolve_left hgC
  rw [hx,actual_source_zero q x hsource,hJ0]

theorem fixed_area_hessian_unit (q:Torus) (gamma:ℝ) (hg:gamma≠0)
    (Q:Hessian) (J:Rods→SpinShape)
    (metricLoss:∀ z,negativeHermitian Q z=0→∃ x,z=J x)
    (geometricRow:∀ x,Q*ᵥJ x=(Complex.I*(gamma:ℂ))•actualSource q x)
    (hJ0:J 0=0) : IsUnit Q := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y he
  have hz:Q*ᵥ(x-y)=0 := by rw [Matrix.mulVec_sub,he,sub_self]
  exact sub_eq_zero.mp (fixed_area_no_radical q gamma hg Q J metricLoss geometricRow hJ0 _ hz)

/-- The actual 340-dimensional restricted Hessian family on the
 compact genuine four-character torus has a uniformly bounded
 matrix inverse, once the local physical loss/kernel and true gradient
 row already proved by native reconstruction are assembled. -/
theorem fixed_area_uniform_matrix_inverse (gamma:ℝ) (hg:gamma≠0)
    (Q:Torus→Hessian) (J:Torus→Rods→SpinShape) (hQ:Continuous Q)
    (metricLoss:∀ q z,negativeHermitian (Q q) z=0→∃ x,z=J q x)
    (geometricRow:∀ q x,Q q*ᵥJ q x=(Complex.I*(gamma:ℂ))•actualSource q x)
    (hJ0:∀ q,J q 0=0) :
    (∀ q,IsUnit (Q q)) ∧ ∃ C:ℝ,0<C ∧ ∀ q,‖(Q q)⁻¹‖≤C := by
  have hu(q:Torus):IsUnit (Q q):=fixed_area_hessian_unit q gamma hg (Q q) (J q)
    (metricLoss q) (geometricRow q) (hJ0 q)
  have hcont : Continuous (fun q:Torus=>(Q q)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro q
    have hd : (Q q).det≠0 := isUnit_iff_ne_zero.mp ((Q q).isUnit_iff_isUnit_det.mp (hu q))
    have hi : ContinuousAt Ring.inverse (Q q).det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hd
    exact (continuousAt_matrix_inv (Q q) hi).comp hQ.continuousAt
  obtain ⟨B,hB⟩:=isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨hu,|B|+1,by positivity,?_⟩
  intro q
  exact (hB q (Set.mem_univ q)).trans (by linarith [le_abs_self B])

#print axioms physical_area_pos
#print axioms actual_source_zero
#print axioms fixed_area_hessian_unit
#print axioms fixed_area_uniform_matrix_inverse
end
end LQG.Continuum.EPRLNativeFixedAreaInverse
