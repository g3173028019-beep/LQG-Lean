import LQG.SpinFoam.RepairMelonCollisionEnvelope
import LQG.SpinFoam.RepairMelonGroupFubini

namespace LQG.SpinFoam.Melon
open Complex Matrix Finset MeasureTheory LightlikePort Edge Magnetic
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open scoped ComplexConjugate Matrix ENNReal
noncomputable section
set_option maxHeartbeats 350000

lemma internal_scaled_bound (γ:ℝ)(n:Spins)(b:External→ℕ)(A B:Boundary)(g:GroupPair)(i:Internal) :
    ENNReal.ofReal ‖(dim (n i):ℂ)^2 * (∫z:rotations,internalPair γ n b A B g i z ∂rotationMeasure)‖ ≤
      (collisionConstant*collisionENN (relativeFace g.1 i))*
      (collisionConstant*collisionENN (relativeFace g.2 i)) := by
  simp only [internalPair,propPair,physical_prop,boundary,degree_in,front,back,dif_pos i.2,
    separateFlags,dim,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one]
  exact physical_bound_angular γ (n i) _ _ _ _

lemma external_scaled_bound (γ:ℝ)(n:Spins)(b:External→ℕ)(A B:Boundary)(g:GroupPair)(i:External) :
    ENNReal.ofReal ‖(dim (b i):ℂ)*(∫z:SU2,externalPair γ n b A B g i z ∂H)‖ ≤
      ENNReal.ofReal (dim (b i)^3) *
      (collisionENN (relativeFace g.1 i)*collisionENN (relativeFace g.2 i)) := by
  let P₁:=sphericalBound (coshDist (relativeFace g.1 i))
  let P₂:=sphericalBound (coshDist (relativeFace g.2 i))
  let d:=dim (b i)
  have hR (z:SU2):‖externalPair γ n b A B g i z‖≤(d*P₁)*(d*P₂) := by
    unfold externalPair propPair
    rw [norm_mul,norm_conj]
    apply mul_le_mul
    · simpa only [boundary,degree_out,←fixLast_eq_gauge,relativeFace,dim,d,P₁] using
        face_norm_general_bound γ (boundary n b A (separateFlags ((fun _=>(1,1)),fun _=>z))) g.1 i
    · simpa only [boundary,degree_out,←fixLast_eq_gauge,relativeFace,dim,d,P₂] using
        face_norm_general_bound γ (boundary n b B (separateFlags ((fun _=>(1,1)),fun _=>z))) g.2 i
    · exact norm_nonneg _
    · exact mul_nonneg (dim_pos _).le (sphericalBound_pos _).le
  have hInt: ‖∫z:SU2,externalPair γ n b A B g i z ∂H‖ ≤ (d*P₁)*(d*P₂) := by
    have hC : 0≤(d*P₁)*(d*P₂) := mul_nonneg
      (mul_nonneg (dim_pos _).le (sphericalBound_pos _).le)
      (mul_nonneg (dim_pos _).le (sphericalBound_pos _).le)
    have h:=norm_integral_le_of_norm_le_const (μ:=H) (C:=(d*P₁)*(d*P₂)) (ae_of_all _ hR)
    simpa using h
  calc
    _ ≤ ENNReal.ofReal (d*((d*P₁)*(d*P₂))) := by
      apply ENNReal.ofReal_le_ofReal
      rw [norm_mul,norm_real,Real.norm_of_nonneg (dim_pos _).le]
      exact mul_le_mul_of_nonneg_left hInt (dim_pos _).le
    _ = ENNReal.ofReal (d^3)*(sphericalENN (relativeFace g.1 i)*sphericalENN (relativeFace g.2 i)) := by
      rw [show d*((d*P₁)*(d*P₂))=d^3*(P₁*P₂) by ring,
        ENNReal.ofReal_mul (pow_nonneg (dim_pos (b i)).le 3),ENNReal.ofReal_mul (sphericalBound_pos _).le]
      rfl
    _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' (spherical_le_collision _) (spherical_le_collision _))

def melonConstant (b:External→ℕ):ℝ≥0∞ :=
  (∏_i:Internal,collisionConstant*collisionConstant) * ∏i:External,ENNReal.ofReal (dim (b i)^3)

lemma melonConstant_finite (b:External→ℕ):melonConstant b<⊤ := by
  unfold melonConstant collisionConstant
  apply ENNReal.mul_lt_top
  · exact ENNReal.prod_lt_top fun _ _=>ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  · exact ENNReal.prod_lt_top fun _ _=>ENNReal.ofReal_lt_top

lemma weighted_angular_bound (γ:ℝ)(n:Spins)(b:External→ℕ)(A B:Boundary)(g:GroupPair) :
    ENNReal.ofReal ‖(sewWeight n b:ℂ)*(∫u:Rays,groupPairKernel γ n b A B (u,g) ∂U)‖ ≤
      melonConstant b * (collisionVertex g.1 * collisionVertex g.2) := by
  rw [angular_product_exact,weights]
  have he : ((↑((∏ i:Internal,dim (n i)^2)*∏e:External,dim (b e)):ℂ) *
      ((∏i:Internal,∫z:rotations,internalPair γ n b A B g i z ∂rotationMeasure)*
        (∏i:External,∫z:SU2,externalPair γ n b A B g i z ∂H))) =
      (∏i:Internal,(dim (n i):ℂ)^2*(∫z:rotations,internalPair γ n b A B g i z ∂rotationMeasure))*
      (∏i:External,(dim (b i):ℂ)*(∫z:SU2,externalPair γ n b A B g i z ∂H)) := by
    simp only [ofReal_mul,ofReal_prod,ofReal_pow,Finset.prod_mul_distrib];ring
  rw [he]
  rw [norm_mul,ENNReal.ofReal_mul (norm_nonneg _),norm_prod,norm_prod,
    ENNReal.ofReal_prod_of_nonneg (fun _ _=>norm_nonneg _),
    ENNReal.ofReal_prod_of_nonneg (fun _ _=>norm_nonneg _)]
  calc
    _ ≤ (∏i:Internal, (collisionConstant*collisionENN (relativeFace g.1 i))*
      (collisionConstant*collisionENN (relativeFace g.2 i))) *
      (∏i:External, ENNReal.ofReal (dim (b i)^3) *
        (collisionENN (relativeFace g.1 i)*collisionENN (relativeFace g.2 i))) := by
        exact mul_le_mul' (Finset.prod_le_prod fun i _=>internal_scaled_bound γ n b A B g i)
          (Finset.prod_le_prod' fun i _=>external_scaled_bound γ n b A B g i)
    _ = _ := by
      unfold melonConstant collisionVertex
      simp only [←Fintype.prod_subtype_mul_prod_subtype inside,Finset.prod_mul_distrib]
      ring

/-- The actual original uncut sewn EPRL coefficient satisfies the derived
global Schatten bound with only one dimension factor per internal face. -/
theorem original_melon_global_bound (b:External→ℕ) :
    ∃ C:ℝ,0≤C ∧ ∀ (γ:ℝ)(A B:Boundary)(ca cb:ℕ)(n:Spins),
      ‖pairTerm γ b A B ca cb n‖ ≤ C*faceWeight n := by
  let C₀:=melonConstant b*(∫⁻G,collisionVertex G ∂gaugeHaar)^2
  have Cfin:C₀<⊤:=ENNReal.mul_lt_top (melonConstant_finite b)
    (ENNReal.pow_lt_top collisionVertex_finite)
  refine ⟨C₀.toReal,ENNReal.toReal_nonneg,?_⟩
  intro γ A B ca cb n
  have weight_nonneg:0≤faceWeight n:=Finset.prod_nonneg fun _ _=>(dim_pos _).le
  have hI : ENNReal.ofReal ‖(sewWeight n b:ℂ) *
      ∫g:GroupPair,∫u:Rays,groupPairKernel γ n b A B (u,g) ∂U ∂groupPairMeasure‖≤C₀ := by
    rw [←integral_const_mul]
    let F:GroupPair→ℂ:=fun g=>(sewWeight n b:ℂ)*(∫u:Rays,groupPairKernel γ n b A B (u,g) ∂U)
    change ENNReal.ofReal ‖∫g:GroupPair,F g ∂groupPairMeasure‖≤C₀
    rw [ofReal_norm]
    calc
      _ ≤ ∫⁻g, ‖F g‖ₑ ∂groupPairMeasure := eNorm_integral_le_lintegral_eNorm F
      _ ≤ ∫⁻g:GroupPair,melonConstant b*(collisionVertex g.1*collisionVertex g.2) ∂groupPairMeasure := by
        apply lintegral_mono
        intro g
        change ‖F g‖ₑ ≤ melonConstant b*(collisionVertex g.1*collisionVertex g.2)
        rw [←ofReal_norm]
        exact weighted_angular_bound γ n b A B g
      _ = C₀ := by
        have hm:Measurable (fun g:GroupPair=>collisionVertex g.1*collisionVertex g.2):=
          (collisionVertex_meas.comp measurable_fst).mul (collisionVertex_meas.comp measurable_snd)
        rw [lintegral_const_mul _ hm]
        change melonConstant b * (∫⁻g:GroupPair,collisionVertex g.1*collisionVertex g.2
          ∂gaugeHaar.prod gaugeHaar)=_
        rw [lintegral_prod_mul collisionVertex_meas.aemeasurable collisionVertex_meas.aemeasurable]
        unfold C₀
        rw [pow_two]
  have hReal : ‖(sewWeight n b:ℂ) *
      ∫g:GroupPair,∫u:Rays,groupPairKernel γ n b A B (u,g) ∂U ∂groupPairMeasure‖≤C₀.toReal := by
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.toReal_mono Cfin.ne hI
  rw [groupPair_exact]
  have eq : conj ((-1:ℂ)^ca)*(-1:ℂ)^cb*↑(faceWeight n*sewWeight n b)*
      (∫g:GroupPair,∫u:Rays,groupPairKernel γ n b A B (u,g) ∂U ∂groupPairMeasure) =
    (conj ((-1:ℂ)^ca)*(-1:ℂ)^cb)*(faceWeight n:ℂ)*
      ((sewWeight n b:ℂ)*(∫g:GroupPair,∫u:Rays,groupPairKernel γ n b A B (u,g) ∂U ∂groupPairMeasure)) := by
    push_cast;ring
  rw [eq]
  simp only [norm_mul,norm_conj,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_real,
    Real.norm_of_nonneg weight_nonneg]
  simpa only [mul_comm,norm_mul,norm_real] using mul_le_mul_of_nonneg_left hReal weight_nonneg

#print axioms original_melon_global_bound
end
end LQG.SpinFoam.Melon
