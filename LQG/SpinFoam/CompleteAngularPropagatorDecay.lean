import LQG.SpinFoam.UniformAngularWindow
import LQG.SpinFoam.FirstAnchorHaarBound

/-! No angular cutoff: an individually nonmatching physical Lorentzian
EPRL face is uniformly rapidly decreasing relative to the actual
spherical envelope πr/sinh r. Both compact charts refer to the same
CP¹ observable and the same relative Lorentz element. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open MeasureTheory Complex Set Metric GroupHessian KernelIBP
open scoped ContDiff
noncomputable section
def propag(n m:ℕ)(p:ℝ)(X Y:Frame)(ξ η:Spinor):ℂ:=∫u,integrand n m p X Y ξ η (chart u)
def subchart(b:ℂ→ℝ)(n m:ℕ)(p:ℝ)(X Y:Frame)(ξ η:Spinor):ℂ:=∫u,(b u:ℂ)*integrand n m p X Y ξ η (chart u)
theorem subchart_eq(b:ℂ→ℝ)(n m:ℕ)(p:ℝ)(X Y:Frame)(ξ η:Spinor):
    subchart b n m p X Y ξ η=(constantMass X Y:ℂ)*obs n p X Y ξ η m (liftWindow b):=by
  unfold subchart obs moment;rw [←integral_const_mul];apply integral_congr_ae;apply ae_of_all;intro u
  dsimp only;unfold integrand;rw [←restore_density X Y u,ofReal_mul]
  change _=(constantMass X Y:ℂ)*(field n p X Y ξ η (chart u)^m*((rho (Aparam X Y u):ℂ)*(b u:ℂ)))
  ring
theorem mass_denP(X Y:Frame):constantMass X Y*(∫u,denP X Y u)=mass2 X Y:=by
  rw [←integral_const_mul,mass2];apply integral_congr_ae;apply ae_of_all;intro u
  dsimp only;rw [denP,restore_density,pairMass,←frame_length_form,←frame_length_form];rfl
theorem subchart_decay(k n:ℕ)(p:ℝ){ξ η:Spinor}(ux:sizeSq ξ=1)(uy:sizeSq η=1){ε:ℝ}(ep:0<ε)
    {b:ℂ→ℝ}(sb:ContDiff ℝ ∞ b)(wb:tsupport b⊆closedBall 0 2):∃C:ℝ,0≤C ∧ ∀X Y:Frame,ε≤columnMis X Y ξ (antipode η)→∀m:ℕ,
      ((m+1:ℕ):ℝ)^k*‖subchart b (n+1) (m+1) p X Y ξ η‖≤C*mass2 X Y:=by
  obtain ⟨C,cp,H⟩:=chart_decay k n p ux uy ep sb wb
  refine ⟨C,cp,?_⟩;intro X Y mis m
  rw [subchart_eq,norm_mul,Complex.norm_real,Real.norm_of_nonneg (const_pos X Y).le,←mass_denP]
  calc _ = constantMass X Y*(((m+1:ℕ):ℝ)^k*‖obs (n+1) p X Y ξ η (m+1) (liftWindow b)‖):=by ring
       _ ≤ constantMass X Y*(C*(∫u,denP X Y u)):=mul_le_mul_of_nonneg_left (H X Y mis m) (const_pos X Y).le
       _ = _:=by ring
theorem smooth_full(n m:ℕ)(p:ℝ)(X Y:Frame)(ξ η:Spinor):ContDiff ℝ ∞ (fun u=>integrand n m p X Y ξ η (chart u)):=by
  have H:ContDiff ℝ ∞ (fun u:ℂ=>constantMass X Y*rho (Aparam X Y u)):=contDiff_const.mul (smooth_rho X Y)
  simp_rw [restore_density] at H
  exact ((k_smooth n p X Y ξ η).pow m).mul (smLift H)
theorem integrable_full(n m:ℕ)(p:ℝ)(X Y:Frame){ξ η:Spinor}(ux:sizeSq ξ=1)(uy:sizeSq η=1):
    Integrable (fun u=>integrand n m p X Y ξ η (chart u)):= (frame_pair_integrable X Y).mono'
      (smooth_full n m p X Y ξ η).continuous.aestronglyMeasurable (ae_of_all _ (full_chart_envelope n m p X Y ux uy))
theorem propag_atlas(n m:ℕ)(p:ℝ)(X Y:Frame){ξ η:Spinor}(ux:sizeSq ξ=1)(uy:sizeSq η=1):
    propag n m p X Y ξ η=subchart northW n m p X Y ξ η+subchart southW n m p (flipFrame*X) (flipFrame*Y) ξ η:=by
  let F:=integrand n m p X Y ξ η
  have nn(u:ℂ):0 ≤ northW u:=cut.nonneg
  have oo(u:ℂ):northW u ≤ 1:=cut.le_one
  have itn:Integrable (fun u=>(northW u:ℂ)*F (chart u)):=(integrable_full n m p X Y ux uy).bdd_mul (c:=1) (smLift atlas_smooth.1).continuous.aestronglyMeasurable
    (ae_of_all _ fun u=>by change ‖((northW u:ℝ):ℂ)‖≤(1:ℝ);rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (nn u)];exact cut.le_one)
  have its:Integrable (fun u=>((1-northW u:ℝ):ℂ)*F (chart u)):=(integrable_full n m p X Y ux uy).bdd_mul
    (smLift (contDiff_const.sub atlas_smooth.1)).continuous.aestronglyMeasurable (c:=1) (ae_of_all _ fun u=>by
      change ‖((1-northW u:ℝ):ℂ)‖≤(1:ℝ);rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (oo u))];linarith [nn u])
  have S:=south_change F (integrand_hom n m p X Y ξ η)
  simp only [Complex.real_smul] at S
  have t:subchart southW n m p (flipFrame*X) (flipFrame*Y) ξ η=(∫u,((1-northW u:ℝ):ℂ)*F (chart u)):=by
    rw [S];unfold subchart;apply integral_congr_ae;apply ae_of_all;intro u;dsimp only;rw [←south_north]
  rw [t,subchart,←integral_add itn its];apply integral_congr_ae;apply ae_of_all;intro u
  change F (chart u)= (northW u:ℂ)*F (chart u)+((1-northW u:ℝ):ℂ)*F (chart u)
  push_cast;ring
theorem face_decay(k n:ℕ)(p:ℝ){ξ η:Spinor}(ux:sizeSq ξ=1)(uy:sizeSq η=1){ε:ℝ}(ep:0<ε):
    ∃C:ℝ,0≤C ∧ ∀X Y:Frame,ε≤columnMis X Y ξ (antipode η)→∀m:ℕ,
      ((m+1:ℕ):ℝ)^k*‖propag (n+1) (m+1) p X Y ξ η‖≤C*mass2 X Y:=by
  obtain ⟨A,ap,hA⟩:=subchart_decay k n p ux uy ep atlas_smooth.1 atlas_compact.1
  obtain ⟨B,bp,hB⟩:=subchart_decay k n p ux uy ep atlas_smooth.2 atlas_compact.2
  refine ⟨A+B,add_nonneg ap bp,?_⟩;intro X Y mis m
  have q:mass2 (flipFrame*X) (flipFrame*Y)=mass2 X Y:=by simp [mass2,frame_pair_radial_mass]
  have h:=hB (flipFrame*X) (flipFrame*Y) (by rwa [flip_mis]) m
  rw [q] at h
  rw [propag_atlas _ _ _ _ _ ux uy,add_mul]
  exact (mul_le_mul_of_nonneg_left (norm_add_le ..) (by positivity)).trans (by rw [mul_add];exact add_le_add (hA X Y mis m) h)
#print axioms face_decay
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
