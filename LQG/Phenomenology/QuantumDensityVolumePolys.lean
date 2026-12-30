import LQG.Phenomenology.QuantumDensityFluxLaw

/-! # Every positive volume site has a physical density polynomial
Column identities are derived by self-adjointness from the exact
rows; the three-term recurrence then prepares each |ν=4λ(n+1)⟩ as
P_n(D)|4λ⟩. In particular the polynomials are orthonormal for the
actual measured law, not for an independently selected weight. -/
namespace LQG.Phenomenology.DensityVolume
open LQG.Phenomenology.QuantumDensity LQG.Phenomenology.DensityMeasure
open Complex Real Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

def transfer:C(ℝ,ℝ)→⋆ₐ[ℝ]AlgebraD:=calculus.comp ((⟨Subtype.val, continuous_subtypeVal⟩:C(SpectralPoints,ℝ)).compStarAlgHom' ℝ ℝ)
def middle:C(ℝ,ℝ):=(1/2:ℝ) • 1-ContinuousMap.id ℝ
def poly:ℕ→C(ℝ,ℝ)
  | 0=>1
  | 1=>(hopping 0)⁻¹ • middle
  | n+2=>(hopping (n+1))⁻¹ • (middle*poly (n+1)-hopping n • poly n)

theorem middle_transfer:transfer middle=(1/2:ℝ) • (1:AlgebraD)-dimensionlessDensity:=by
  unfold middle;rw [map_sub,map_smul,map_one,show transfer (ContinuousMap.id ℝ)=dimensionlessDensity from calculus_id]

theorem middle_value (s:ℝ):middle s=1/2-s:=by simp [middle]
theorem eye_test (j:ℕ)(f:Hilb):inner ℂ (eye j) f=f j:=by rw [eye,lp.inner_single_left,RCLike.inner_apply'];simp
theorem hopping_pos (j:ℕ):0<hopping j:=by unfold hopping;positivity [edge_pos (j+1)]

theorem real_left (r:ℝ)(f g:Hilb):inner ℂ (r • f) g=(r:ℂ)*inner ℂ f g:=by
  rw [←Complex.coe_smul,inner_smul_left,Complex.conj_ofReal]

theorem zero_column:
    dimensionlessDensity (eye 0)=(1/2:ℝ) • eye 0-hopping 0 • eye 1:=by
  apply ext_inner_right ℂ;intro f
  have h:inner ℂ (dimensionlessDensity (eye 0)) f=inner ℂ (eye 0) (dimensionlessDensity f):= (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp density_selfadjoint) _ _
  rw [h,eye_test,boundary_row,inner_sub_left,real_left,real_left,eye_test,eye_test]
  push_cast;rfl

theorem interior_column (n:ℕ):
    dimensionlessDensity (eye (n+1))=(1/2:ℝ) • eye (n+1)-hopping n • eye n-hopping (n+1) • eye (n+2):=by
  apply ext_inner_right ℂ;intro f
  have h:inner ℂ (dimensionlessDensity (eye (n+1))) f=inner ℂ (eye (n+1)) (dimensionlessDensity f):= (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp density_selfadjoint) _ _
  rw [h,eye_test,interior_row,inner_sub_left,inner_sub_left,real_left,real_left,real_left,eye_test,eye_test,eye_test]
  push_cast;rfl

theorem site_preparation (n:ℕ):transfer (poly n) (eye 0)=eye n:=by
  induction n using Nat.twoStepInduction with
  | zero=>change transfer 1 (eye 0)=eye 0;rw [map_one];rfl
  | one=>
    rw [poly,map_smul,middle_transfer]
    change (hopping 0)⁻¹ • ((1/2:ℝ) • eye 0-dimensionlessDensity (eye 0))=eye 1
    rw [zero_column,sub_sub_cancel,inv_smul_smul₀ (hopping_pos 0).ne']
  | more n ih ih'=>
    rw [poly,map_smul,map_sub,map_mul,map_smul]
    change (hopping (n+1))⁻¹ • (transfer middle (transfer (poly (n+1)) (eye 0))-hopping n • transfer (poly n) (eye 0))=eye (n+2)
    rw [ih,ih',middle_transfer]
    change (hopping (n+1))⁻¹ • ((1/2:ℝ) • eye (n+1)-dimensionlessDensity (eye (n+1))-hopping n • eye n)=_
    rw [interior_column,show (1/2:ℝ) • eye (n+1)-((1/2:ℝ) • eye (n+1)-hopping n • eye n-hopping (n+1) • eye (n+2))-hopping n • eye n=hopping (n+1) • eye (n+2) by abel,
       inv_smul_smul₀ (hopping_pos _).ne']

theorem trans_symmetric (f:C(ℝ,ℝ)):(transfer f).IsSymmetric:=by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp;change star (transfer f)=transfer f;rw [←map_star];rfl

theorem bilinear_spectral (j k:ℕ)(f:C(ℝ,ℝ)):
    (inner ℂ (eye j) (transfer f (eye k))).re=∫s:SpectralPoints,poly j (s:ℝ)*f (s:ℝ)*poly k (s:ℝ) ∂measure:=by
  have hs (u v:Hilb):inner ℂ (transfer (poly j) u) v=inner ℂ u (transfer (poly j) v):=trans_symmetric (poly j) _ _
  rw [←site_preparation j,←site_preparation k,hs,eye_test]
  have h:=law_continuous ((poly j*f*poly k).restrict (spectrum ℝ dimensionlessDensity))
  change (∫s:SpectralPoints,poly j (s:ℝ)*f (s:ℝ)*poly k (s:ℝ) ∂measure)=(transfer (poly j*f*poly k) (eye 0) 0).re at h
  rw [map_mul,map_mul] at h;exact h.symm

theorem orthonormal (j k:ℕ):
    (∫s:SpectralPoints,poly j (s:ℝ)*poly k (s:ℝ) ∂measure)=if j=k then 1 else 0:=by
  have h:=bilinear_spectral j k 1
  simp only [map_one,ContinuousMap.one_apply,mul_one] at h
  rw [←h,eye_test];change ((eye k) j).re=_
  by_cases h':j=k
  · subst j;simp [eye]
  · simp [eye,lp.single_apply_ne _ _ _ h',h']

end
end LQG.Phenomenology.DensityVolume
#print axioms LQG.Phenomenology.DensityVolume.site_preparation
#print axioms LQG.Phenomenology.DensityVolume.bilinear_spectral
