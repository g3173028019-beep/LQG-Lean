import LQG.SpinFoam.MelonSchurCycle
/-! For every pair of Lorentz frames, not just generic ones, alignment
of a transported local Weyl line with a given nonzero spinor can occur
at at most one affine CP¹ point. It has zero actual projective chart
Lebesgue measure. No evaluation of an oscillatory integral is needed. -/
namespace LQG.SpinFoam.Melon
open Complex MeasureTheory Filter
noncomputable section
lemma projective_line_null (X:Frame)(w:Spinor)(nw:w≠(0,0)):
    ∀ᵐ u:ℂ,areaDet w (transport X (chart u))≠0:=by
  rw [ae_iff]
  apply Set.Subsingleton.measure_zero
  intro u hu v hv
  obtain ⟨cu,Cu⟩:∃c,transport X (chart u)=scale c w:=(det_zero_iff w _ nw).mp (by simpa only [Set.mem_setOf_eq,not_not] using hu)
  obtain ⟨cv,Cv⟩:∃c,transport X (chart v)=scale c w:=(det_zero_iff w _ nw).mp (by simpa only [Set.mem_setOf_eq,not_not] using hv)
  have T:areaDet (transport X (chart u)) (transport X (chart v))=0:=by rw [Cu,Cv];unfold areaDet scale;ring
  rw [transport_determinant] at T
  exact (sub_eq_zero.mp (by simpa [areaDet,chart] using T : v-u=0)).symm
lemma strict_normalized_overlap (v w:Spinor)(v0:v≠(0,0))(w0:w≠(0,0))(neq:areaDet v w≠0):
    ‖herm (unitRay v) (unitRay w)‖<1:=by
  let c:=fun z:Spinor=>(↑((Real.sqrt (sizeSq z))⁻¹):ℂ)
  have nc(z:Spinor)(nz:z≠(0,0)):c z≠0:=by unfold c;exact ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (sizeSq_pos nz)).ne')
  have muldet:areaDet (unitRay v) (unitRay w)=c v*c w*areaDet v w:=by unfold unitRay c scale areaDet;ring
  have pos:=normSq_pos.mpr (show areaDet (unitRay v) (unitRay w)≠0 by rw [muldet];exact mul_ne_zero (mul_ne_zero (nc v v0) (nc w w0)) neq)
  have h:=lagrange (unitRay v) (unitRay w)
  rw [unitRay_norm v0,unitRay_norm w0,mul_one,normSq_eq_norm_sq] at h
  nlinarith only [h,pos,sq_nonneg (‖herm (unitRay v) (unitRay w)‖-1)]
lemma strict_first (γ:ℝ)(x:XY)(e:Internal)
    (h:areaDet (endpoint x.2 e false) (endpoint x.1 e false)≠0):
    ‖returnPhase γ x e‖<1:=by
  have src:‖physicalOverlap x e false‖<1:=strict_normalized_overlap _ _ (transport_ne_zero _ (chart_ne _)) (transport_ne_zero _ (chart_ne _)) h
  have dst:‖physicalOverlap x e true‖≤1:=Magnetic.overlap_le_one (node_unit x.2 e true) (node_unit x.1 e true)
  simp only [returnPhase,relativeBoost,norm_mul,norm_conj,boost_unit,one_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) dst).trans_lt src
#print axioms projective_line_null
#print axioms strict_first
end
end LQG.SpinFoam.Melon
