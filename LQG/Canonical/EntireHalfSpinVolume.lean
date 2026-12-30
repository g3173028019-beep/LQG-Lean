import LQG.Canonical.HalfGaussCompleteness
import LQG.Canonical.VarHalfSpinWitness

/-! Full spectral block, not just a prepared orientation eigenvector.
For ANY four-half-spin Gauss intertwiner the unsigned graph-projective
RS acts by one positive scalar; the tangent-sensitive AL value only
depends on the signed four-triple sum. -/
namespace LQG.Canonical.CoarseTetra.Full
noncomputable section
open Matrix Finset LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.HalfSpinActual
open LQG.Geometry.PauliGrasp LQG.Geometry.TetraGrasp LQG.Geometry.SingletKernel
open LQG.Canonical.VarTetra LQG.Canonical.VarTetra.Realized
open LQG.Geometry.FourVolumeRegularizations LQG.Geometry.ActualVolume LQG.Geometry.FluxTetrahedron
theorem resolution (u v:ℂ):
    pack u v=((u+v/2)/(2*(root3:ℂ))+v/(4*Complex.I)) •eigenstate (root3:ℂ)+
      (-(u+v/2)/(2*(root3:ℂ))+v/(4*Complex.I)) •eigenstate ((-root3:ℝ):ℂ):=by
  have hn:(root3:ℂ)≠0:=Complex.ofReal_ne_zero.mpr root3_positive.ne'
  funext s
  simp only [pack,eigenstate,toState,sample,oriented,pair,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_neg]
  field_simp [hn,Complex.I_ne_zero];ring
theorem scalar_block (A:Mat B) (c:ℂ)
    (hp:A*ᵥeigenstate (root3:ℂ)=c •eigenstate (root3:ℂ))
    (hm:A*ᵥeigenstate ((-root3:ℝ):ℂ)=c •eigenstate ((-root3:ℝ):ℂ))
    {w:B→ℂ} (hw:gauss (geomLegs n) w):A*ᵥw=c •w:=by
  obtain ⟨u,v,h⟩:=spans hw
  rw [h,resolution,mulVec_add,mulVec_smul,mulVec_smul,hp,hm,smul_add]
  rw [smul_comm _ c,smul_comm _ c]
theorem whole_RS (κ:ℝ) {w:B→ℂ} (hw:gauss (geomLegs n) w):
    RSvolume κ n*ᵥw=(volume κ:ℂ) •w:=by
  have branch (t:ℝ) (ht:t^2=3) (hs:|t|=root3):
      RSvolume κ n*ᵥeigenstate (t:ℂ)=(volume κ:ℂ) •eigenstate (t:ℂ):=by
    have h:=RS_four_eigen κ n _ (t/4) (eigenstate_gauss (t:ℂ)) (eigenstate_grasp t ht)
    rw [abs_div,hs,abs_of_pos (by norm_num: (0:ℝ)<4),show (4:ℝ)*(root3/4)=root3 by ring] at h
    exact h
  have h:root3^2=3:=Real.sq_sqrt (by norm_num)
  apply scalar_block _ _ (branch _ h (abs_of_pos root3_positive)) _ hw
  exact branch _ (by simpa using h) (by rw [abs_neg,abs_of_pos root3_positive])
theorem whole_AL (κ:ℝ) (X:Fin 4→V) {w:B→ℂ} (hw:gauss (geomLegs n) w):
    Vop κ n X*ᵥw=(Real.sqrt (κ^3*(|sigma X| * root3/4)/8):ℂ) •w:=by
  have branch (t:ℝ) (ht:t^2=3) (hs:|t|=root3):
      Vop κ n X*ᵥeigenstate (t:ℂ)=(Real.sqrt (κ^3*(|sigma X| * root3/4)/8):ℂ) •eigenstate (t:ℂ):=by
    have h:=AL_four_eigen κ n X _ (t/4) (eigenstate_gauss (t:ℂ)) (eigenstate_grasp t ht)
    simpa only [shape,abs_mul,abs_div,hs,abs_of_pos (by norm_num: (0:ℝ)<4),mul_div_assoc] using h
  have h:root3^2=3:=Real.sq_sqrt (by norm_num)
  apply scalar_block _ _ (branch _ h (abs_of_pos root3_positive)) _ hw
  exact branch _ (by simpa using h) (by rw [abs_neg,abs_of_pos root3_positive])
#print axioms scalar_block
#print axioms whole_RS
#print axioms whole_AL
end
end LQG.Canonical.CoarseTetra.Full
