import LQG.Continuum.HanParityRows
import LQG.Continuum.TopologicalSign
/-! Fix the actual phase of the signed CP¹ Lorentz spin rows by matching the
nonshrinking neighborhood to the independently computed central polynomial.
The sign is fixed by area parity and eta; it is not fitted per configuration. -/
noncomputable section
open Set Filter Finset
open scoped Topology
namespace LQG.Continuum.Pocket
open Angular Transfer HanFace CenterResidue
private theorem unique_unit_multiplier {q s a:ℝ}(u:q=1 ∨ q= -1)(v:s=1 ∨ s= -1)
 (x:0<q*a)(y:0<s*a):q=s:=by rcases u with rfl|rfl <;>rcases v with rfl|rfl <;>linarith
theorem prescribed_row_phase {t:ℝ}(ht:t∈band)(nt:eta t≠0):
 ∃L:ℕ,∃b:ℝ,100/101<b ∧ b<1 ∧ ∀ᶠm:ℕ in atTop,LocalSign t m L b (Sheet.cutoffPhase t m):=by
  obtain ⟨L,b,b0,b1,H⟩:=physical_parity_rows ht nt
  refine ⟨L,b,b0,b1,?_⟩
  filter_upwards [H,Sheet.measured_phase ht nt] with m J F
  obtain ⟨q,unit,h⟩:=J
  have z:=h true (stamp true) (fun i=>(stamp_unit true i).le) (fun i _=>show b≤ marked true (stamp true) i by rw [marked,stamp_sq];exact b1.le)
  have g:MatrixClass.su2HalfTr Lightlike.SU2.negOne= -1:=by simp [MatrixClass.su2HalfTr,Lightlike.SU2.negOne_coe]
  have sign:Cube.negative Lightlike.SU2.negOne=true:=by simp [Cube.negative,g]
  have cb:Sheet.goodCut t< |MatrixClass.su2HalfTr Lightlike.SU2.negOne|:=by simpa [g] using Sheet.good_lt_one nt
  have y:=F Lightlike.SU2.negOne cb
  simp only [sign,Cube.bitCount,↓reduceIte,pow_one] at y z
  rw [center_mean] at z
  unfold Sheet.physical at y;rw [g] at y
  have eq:q=Sheet.cutoffPhase t m:=unique_unit_multiplier unit (Sheet.phase_cases t m) z y
  rwa [←eq]
#print axioms prescribed_row_phase
end LQG.Continuum.Pocket
