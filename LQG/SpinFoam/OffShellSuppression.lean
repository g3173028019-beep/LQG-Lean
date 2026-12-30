import LQG.SpinFoam.ProjectiveMisalignment
import LQG.SpinFoam.ReggeSpinorIntegration
import LQG.SpinFoam.VertexContinuity
import Mathlib.Analysis.SpecificLimits.Normed

/-! Off shell with mismatched pulled-back incident rays, one complete CP¹
propagator (not just a pointwise exponential) is suppressed exponentially.
The ten-spinor integral then vanishes after large-spin scaling even with
all ten representation-dimension factors included. Fixed frames only. -/
namespace LQG.SpinFoam.Laplace
open Complex Real Filter MeasureTheory Finset
open scoped Topology BigOperators
noncomputable section

theorem offshell_face_bound (X Y:Frame) {ξ η:Spinor} (hξ:sizeSq ξ=1) (hη:sizeSq η=1) (hm:mismatch X Y ξ η≠0):
    ∃ q:ℝ,0≤q ∧ q<1 ∧ ∀ (γ:ℝ) (n:ℕ),
    ‖∫z:ℂ,chartDensity γ n X Y ξ η z‖≤q^n*(∫z:ℂ,pairMass X Y z) := by
  obtain ⟨r,hr,h1,H⟩:=projective_gap X Y hξ hη hm
  let q:=Real.sqrt r
  have hq:0≤q:=Real.sqrt_nonneg _
  have qq:q^2=r:=Real.sq_sqrt hr
  have small:q<1:=by nlinarith
  refine ⟨q,hq,small,?_⟩
  intro γ n
  have ker(z:ℂ): ‖eprlIntegrand γ n X Y (chart z) ξ η‖≤q^n := by
    apply (sq_le_sq₀ (norm_nonneg _) (pow_nonneg hq _)).mp
    rw [←normSq_eq_norm_sq,eprlIntegrand_normSq,←pow_mul,mul_comm n 2,pow_mul,qq]
    exact pow_le_pow_left₀ (mul_nonneg (projection_nonneg ..) (projection_nonneg ..)) (H _ (chart_ne _)) _
  rw [←integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (propagator_absolutely_integrable γ n X Y hξ hη).norm ((frame_pair_integrable X Y).const_mul (q^n))
  intro z
  have positive:=mul_pos (sizeSq_pos (transport_ne_zero X (chart_ne z))) (sizeSq_pos (transport_ne_zero Y (chart_ne z)))
  change ‖chartDensity γ n X Y ξ η z‖ ≤ q^n*pairMass X Y z
  rw [chartDensity,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos positive,pairMass,←frame_length_form,←frame_length_form,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (ker z) (inv_nonneg.mpr positive.le)

def physicalFace (γ:ℝ) (n:ℕ) (X Y:Frame) (ξ η:Spinor):ℂ:=coherentPhase γ*((n:ℂ)+1)*∫x:ℂ,chartDensity γ n X Y ξ η x

theorem physical_norm_at_most_one (γ:ℝ) (n:ℕ) (X Y:Frame) {ξ η:Spinor} (hx:sizeSq ξ=1) (hy:sizeSq η=1):
    ‖physicalFace γ n X Y ξ η‖≤1 := by
  have W:(↑n+1:ℂ)=↑((n:ℝ)+1):=by norm_cast
  simp only [physicalFace,norm_mul,coherentPhase_norm,W,norm_real,Real.norm_of_nonneg (by positivity : 0≤(n:ℝ)+1)]
  apply (mul_le_mul_of_nonneg_left (face_spin_bound γ n X Y ξ η hx hy) (by positivity)).trans_eq
  field_simp [Real.pi_ne_zero]

theorem offshell_face_limit (γ:ℝ) (X Y:Frame) {ξ η:Spinor} (hx:sizeSq ξ=1) (hy:sizeSq η=1) (hm:mismatch X Y ξ η≠0):
    Tendsto (fun n:ℕ=>physicalFace γ n X Y ξ η) atTop (𝓝 0) := by
  obtain ⟨q,hq,h1,H⟩:=offshell_face_bound X Y hx hy hm
  let C:= (∫z:ℂ,pairMass X Y z)/Real.pi
  have hlim:=((tendsto_self_mul_const_pow_of_lt_one hq h1).add (tendsto_pow_atTop_nhds_zero_of_lt_one hq h1)).mul_const C
  apply squeeze_zero_norm (a:=fun n:ℕ=>((n:ℝ)*q^n+q^n)*C)
  · intro n
    have W:(↑n+1:ℂ)=↑((n:ℝ)+1):=by norm_cast
    simp only [physicalFace,norm_mul,coherentPhase_norm,W,norm_real,Real.norm_of_nonneg (by positivity : 0≤(n:ℝ)+1)]
    apply (mul_le_mul_of_nonneg_left (H γ n) (by positivity)).trans_eq
    unfold C;ring
  · simpa using hlim

theorem fixedIntegrated_product (γ:ℝ) (D:VertexDatum) (m:ℕ) :
    fixedIntegrated γ D m=∏f:Face,physicalFace γ (D.twoSpin f*m) (D.frame f.1.1) (D.frame f.1.2) (D.front f) (D.back f) := by
  unfold fixedIntegrated physicalFace
  rw [integral_fintype_prod_volume_eq_prod (fun e:Face=>fun u:ℂ=>(coherentPhase γ*(↑(D.twoSpin e*m)+1))*
    chartDensity γ (D.twoSpin e*m) (D.frame e.1.1) (D.frame e.1.2) (D.front e) (D.back e) u)]
  simp only [integral_const_mul]

theorem one_mismatched_face_kills (γ:ℝ) (D:VertexDatum) (e:Face) (hn:0<D.twoSpin e)
    (hm:mismatch (D.frame e.1.1) (D.frame e.1.2) (D.front e) (D.back e)≠0) :
    Tendsto (fun m:ℕ=>fixedIntegrated γ D m) atTop (𝓝 0) := by
  let P(f:Face)(n:ℕ):=physicalFace γ n (D.frame f.1.1) (D.frame f.1.2) (D.front f) (D.back f)
  have H:Tendsto (fun n:ℕ=>P e n) atTop (𝓝 0):=offshell_face_limit γ _ _ (D.unitFront e) (D.unitBack e) hm
  have M:Tendsto (fun m:ℕ=>D.twoSpin e*m) atTop atTop:=tendsto_atTop_mono (fun m=>Nat.le_mul_of_pos_left m hn) tendsto_id
  apply squeeze_zero_norm (a:=fun m:ℕ=>‖P e (D.twoSpin e*m)‖)
  · intro m
    rw [fixedIntegrated_product,norm_prod]
    simpa only [Finset.prod_singleton] using
      Finset.prod_le_prod_of_subset_of_le_one₀ (f:=fun f:Face=>‖P f (D.twoSpin f*m)‖) (Finset.subset_univ {e})
        (fun _ _=>norm_nonneg _) (fun f _ _=>physical_norm_at_most_one γ _ _ _ (D.unitFront f) (D.unitBack f))
  · simpa only [norm_zero,Function.comp_apply] using (H.comp M).norm

#print axioms offshell_face_bound
#print axioms one_mismatched_face_kills
end
end LQG.SpinFoam.Laplace
