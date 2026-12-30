import LQG.Kinematics.RepairQSDRectangularCubicProduct
import LQG.Canonical.HLLActualCubicGrowth
noncomputable section
namespace LQG.Kinematics.ALFourRay
open Matrix Finset ContinuousLinearMap
open LQG.Geometry.ActualAL LQG.Geometry.ActualVolume LQG.Geometry.ALFinite
open LQG.Geometry.PauliGrasp LQG.Geometry.FluxTetrahedron
open LQG.Canonical.HLLActualFluxNorm
open scoped Matrix
set_option maxHeartbeats 150000
variable {E F:Type} [Fintype E] [LinearOrder E] [Fintype F] [LinearOrder F]
theorem actual_cubic_rectangular (n:E→ℕ) (m:F→ℕ) (r:E→Fin 4) (s:F→Fin 4) (τ:Fin 4→V)
    (X:magnetic m→L[ℂ]magnetic n) (J W:ℝ) (hJ:0≤J) (hW:0≤W)
    (hn:spinBudget n≤J) (hm:spinBudget m≤J)
    (hInsert:∀ i a, ‖δ (rayFlux n r i a) (rayFlux m s i a) X‖≤W) :
    ‖δ (actualCub n r τ) (actualCub m s τ) X‖≤72*J^2*W := by
  have he : δ (actualCub n r τ) (actualCub m s τ) X=
      ∑ p:Fin 4×Fin 6, cubicWeight τ p • δ (cubicWord n r p) (cubicWord m s p) X := by
    change LQG.Canonical.HLLActualCubicGrowth.delta X (actualCub n r τ) (actualCub m s τ)=_
    rw [actualCub_words,actualCub_words,LQG.Canonical.HLLActualCubicGrowth.delta_sum]
    apply Finset.sum_congr rfl
    intro p _
    exact LQG.Canonical.HLLActualCubicGrowth.delta_smul X _ _ _
  rw [he]
  have hh (p:Fin 4×Fin 6) : ‖δ (cubicWord n r p) (cubicWord m s p) X‖≤3*J^2*W := by
    let i1 := (rayTriple p.1).1
    let i2 := (rayTriple p.1).2.1
    let i3 := (rayTriple p.1).2.2
    let a1 := (axisTriple p.2).1
    let a2 := (axisTriple p.2).2.1
    let a3 := (axisTriple p.2).2.2
    exact δ_triple_norm (rayFlux n r i1 a1) (rayFlux n r i2 a2) (rayFlux n r i3 a3)
      (rayFlux m s i1 a1) (rayFlux m s i2 a2) (rayFlux m s i3 a3) X J W hJ hW
      ((rayFlux_norm n r i1 a1).trans hn) ((rayFlux_norm n r i2 a2).trans hn)
      ((rayFlux_norm n r i3 a3).trans hn) ((rayFlux_norm m s i1 a1).trans hm)
      ((rayFlux_norm m s i2 a2).trans hm) ((rayFlux_norm m s i3 a3).trans hm)
      (hInsert i1 a1) (hInsert i2 a2) (hInsert i3 a3)
  calc
    _≤∑ p:Fin 4×Fin 6, ‖cubicWeight τ p • δ (cubicWord n r p) (cubicWord m s p) X‖ := norm_sum_le _ _
    _≤∑ p:Fin 4×Fin 6, 3*J^2*W := Finset.sum_le_sum (fun p _=>by
      rw [norm_smul]
      exact (mul_le_mul (cubicWeight_norm τ p) (hh p) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    _=_ := by norm_num; ring

theorem actual_double_cubic_rectangular (n:E→ℕ) (m:F→ℕ) (r:E→Fin 4) (s:F→Fin 4) (τ:Fin 4→V)
    (X:magnetic m→L[ℂ]magnetic n) (J W:ℝ) (hJ:0≤J) (hW:0≤W)
    (hn:spinBudget n≤J) (hm:spinBudget m≤J)
    (hInsert:∀ i a, ‖δ (rayFlux n r i a) (rayFlux m s i a) X‖≤W)
    (hFixed:∀ i a j b, ‖δ (rayFlux n r j b) (rayFlux m s j b)
      (δ (rayFlux n r i a) (rayFlux m s i a) X)‖≤W) :
    ‖δ (actualCub n r τ) (actualCub m s τ) (δ (actualCub n r τ) (actualCub m s τ) X)‖≤
      15552*J^4*W := by
  let A:=actualCub n r τ
  let B:=actualCub m s τ
  let D:=δ A B
  have hQ (i:Fin 4) (a:Axis) :
      ‖D (δ (rayFlux n r i a) (rayFlux m s i a) X)‖≤72*J^2*W :=
    actual_cubic_rectangular n m r s τ _ J W hJ hW hn hm (hFixed i a)
  have hleft (i:Fin 4) (a:Axis) : ‖A*rayFlux n r i a-rayFlux n r i a*A‖≤72*J^3 :=
    actualCub_flux_comm_norm n r τ i a J hn hJ
  have hright (i:Fin 4) (a:Axis) : ‖B*rayFlux m s i a-rayFlux m s i a*B‖≤72*J^3 :=
    actualCub_flux_comm_norm m s τ i a J hm hJ
  have he : D X=∑ p:Fin 4×Fin 6, cubicWeight τ p • δ (cubicWord n r p) (cubicWord m s p) X := by
    change LQG.Canonical.HLLActualCubicGrowth.delta X (actualCub n r τ) (actualCub m s τ)=_
    rw [actualCub_words,actualCub_words,LQG.Canonical.HLLActualCubicGrowth.delta_sum]
    apply Finset.sum_congr rfl
    intro p _
    exact LQG.Canonical.HLLActualCubicGrowth.delta_smul X _ _ _
  have hh (p:Fin 4×Fin 6) : ‖D (δ (cubicWord n r p) (cubicWord m s p) X)‖≤648*J^4*W := by
    unfold cubicWord
    rw [δ_triple,map_add,map_add]
    let i1 := (rayTriple p.1).1
    let i2 := (rayTriple p.1).2.1
    let i3 := (rayTriple p.1).2.2
    let a1 := (axisTriple p.2).1
    let a2 := (axisTriple p.2).2.1
    let a3 := (axisTriple p.2).2.2
    let P1 := rayFlux n r i1 a1
    let P2 := rayFlux n r i2 a2
    let P3 := rayFlux n r i3 a3
    let p1 := rayFlux m s i1 a1
    let p2 := rayFlux m s i2 a2
    let p3 := rayFlux m s i3 a3
    have h1 := two_left_bound A B P1 P2 (δ P3 p3 X) J W hJ hW
      ((rayFlux_norm n r i1 a1).trans hn) ((rayFlux_norm n r i2 a2).trans hn)
      (hleft i1 a1) (hleft i2 a2) (hInsert i3 a3) (hQ i3 a3)
    have h2 := one_each_bound A B P1 p3 (δ P2 p2 X) J W hJ hW
      ((rayFlux_norm n r i1 a1).trans hn) ((rayFlux_norm m s i3 a3).trans hm)
      (hleft i1 a1) (hright i3 a3) (hInsert i2 a2) (hQ i2 a2)
    have h3 := two_right_bound A B p2 p3 (δ P1 p1 X) J W hJ hW
      ((rayFlux_norm m s i2 a2).trans hm) ((rayFlux_norm m s i3 a3).trans hm)
      (hright i2 a2) (hright i3 a3) (hInsert i1 a1) (hQ i1 a1)
    change ‖D (P1.comp (P2.comp (δ P3 p3 X))) +
      D (P1.comp ((δ P2 p2 X).comp p3)) +
      D ((δ P1 p1 X).comp (p2*p3))‖≤_
    exact (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans
      ((add_le_add (add_le_add h1 h2) h3).trans_eq (by ring)))
  change ‖D (D X)‖≤_
  rw [he,map_sum]
  simp only [map_smul]
  calc
    _≤∑ p:Fin 4×Fin 6, ‖cubicWeight τ p • D (δ (cubicWord n r p) (cubicWord m s p) X)‖ :=
      norm_sum_le _ _
    _≤∑ p:Fin 4×Fin 6, 648*J^4*W := Finset.sum_le_sum (fun p _=>by
      rw [norm_smul]
      exact (mul_le_mul (cubicWeight_norm τ p) (hh p) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    _=_ := by norm_num; ring

#print axioms actual_cubic_rectangular
#print axioms actual_double_cubic_rectangular
end LQG.Kinematics.ALFourRay
