import LQG.SpinFoam.RepairGreenPressureSourceDirect
import LQG.SpinFoam.RepairScreenedHaar
namespace LQG.SpinFoam.Edge
open Matrix Finset Complex LightlikePort Magnetic MeasureTheory Filter
open scoped Matrix ComplexConjugate InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 180000

/-- Exact positive complementary spherical weight used in the
preceding analytic w_sigma frame proof; value one at the origin. -/
def complementaryWeight(σ r:ℝ):ℝ:=
  if r=0 then 1 else Real.sinh (σ*r)/(σ*Real.sinh r)

lemma complementary_nonneg(σ r:ℝ)(hσ:0<σ)(hr:0≤r):0≤complementaryWeight σ r:=by
  unfold complementaryWeight
  split
  · norm_num
  · exact div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg hσ.le hr))
      (mul_nonneg hσ.le (Real.sinh_nonneg_iff.mpr hr))

lemma phi_le_complementary(σ r:ℝ)(hσ:0<σ)(hr:0<r):
    phiRadial r≤complementaryWeight σ r:=by
  unfold phiRadial complementaryWeight
  rw [if_neg hr.ne']
  have hs:=Real.sinh_pos_iff.mpr hr
  apply (div_le_div_iff₀ hs (mul_pos hσ hs)).2
  have h:=Real.self_le_sinh_iff.mpr (mul_nonneg hσ.le hr.le)
  nlinarith [mul_nonneg (sub_nonneg.mpr h) hs.le]

/-- Explicit theorem interface to the FIRST ordinary positive
complementary spherical frame theorem in the existing analytic note
weak-spherical-frame-pressure.md, Section 1, Eq.(1).
Its analytic proof is not being counted as newly kernel-verified. -/
def PriorComplementaryFrame(n:ℕ)(γ σ C:ℝ):Prop:=
  ∀v:L2C,
    Integrable (fun X:Frame=>complementaryWeight σ (screenRadius X)*screenEnergy n γ X v) screenHaar ∧
    (∫X:Frame,complementaryWeight σ (screenRadius X)*screenEnergy n γ X v ∂screenHaar)
      ≤ C/((n:ℝ)+1)*‖v‖^2

def ordinaryPrice(n:ℕ)(C:ℝ):ℝ:=(32*(1+Real.cosh 1))*(C/((n:ℝ)+1))

/-- Apply the actual previously proven complementary frame statement:
physical translation, normalized Haar cut, comparison phi<=w_sigma
and original energy. This realizes precisely the ordinary piece,
not an assumed singular bound or a postulated total pressure. -/
theorem actual_ordinaryCost_from_complementary(n:ℕ)(γ σ C:ℝ)(hσ:0<σ)(hσ1:σ<1)
    (B:Frame)(μ:Measure Frame)(ρ:Frame→ℝ)(hμ:μ≤screenHaar)
    (hρ:∀ᵐX ∂μ,0<ρ X∧∃U V:SU2compact,X⁻¹*B=embed U*cartanFrame (2*ρ X)*embed V)
    (hWeak:PriorComplementaryFrame n γ σ C)(v:L2C):
    Integrable (ordinaryCost n γ ρ v) μ∧
      (∫X,ordinaryCost n γ ρ v X ∂μ)≤ordinaryPrice n C*‖v‖^2:=by
  let K:ℝ:=32*(1+Real.cosh 1)
  let w:=screenU n γ B⁻¹ v
  let g(X:Frame):ℝ:=complementaryWeight σ (screenRadius X)*screenEnergy n γ X w
  let F(X:Frame):ℝ:=complementaryWeight σ (screenRadius (B⁻¹*X))*screenEnergy n γ X v
  have e(X:Frame):g (B⁻¹*X)=F X:=by
    unfold g F w
    rw [screenEnergy_covariant,←mul_assoc,mul_inv_cancel,one_mul]
  have hprev:=hWeak w
  have hI:Integrable F screenHaar:=by
    have h:Integrable (g∘(fun X:Frame=>B⁻¹*X)) screenHaar:=
      (measurePreserving_mul_left screenHaar B⁻¹).integrable_comp_of_integrable hprev.1
    simpa only [Function.comp_def,e] using h
  have hB:(∫X,F X ∂screenHaar)≤C/((n:ℝ)+1)*‖v‖^2:=by
    simp_rw [←e]
    rw [integral_mul_left_eq_self]
    simpa only [g,w,screenU_norm] using hprev.2
  have hFn(X:Frame):0≤F X:=by
    unfold F
    exact mul_nonneg (complementary_nonneg σ _ hσ (Real.arcosh_nonneg (coshDist_at_least_one _)))
      (screenEnergy_nonneg _ _ _ _)
  have hFμ:=hI.mono_measure hμ
  have hBμ: (∫X,F X ∂μ)≤C/((n:ℝ)+1)*‖v‖^2:=
    (integral_mono_measure hμ (Filter.Eventually.of_forall hFn) hI).trans hB
  have hK:0≤K:=by unfold K;positivity
  have hmeas:AEStronglyMeasurable (ordinaryCost n γ ρ v) μ:=by
    have hR:Measurable (fun X:Frame=>screenRadius (B⁻¹*X)):=
      screenRadius_measurable.comp (measurable_const.mul measurable_id)
    have hφ:Measurable phiRadial:=by unfold phiRadial;fun_prop
    have hMa:Measurable (fun X:Frame=>K*phiRadial (screenRadius (B⁻¹*X))*screenEnergy n γ X v):=
      (measurable_const.mul (hφ.comp hR)).mul (screenEnergy_meas n γ v)
    apply hMa.aestronglyMeasurable.congr
    filter_upwards [hρ] with X hX
    obtain ⟨U,V,hh⟩:=hX.2
    unfold ordinaryCost K
    rw [source_radius_exact X B (ρ X) hX.1 U V hh]
  have hdom:∀ᵐX ∂μ,0≤ordinaryCost n γ ρ v X∧ordinaryCost n γ ρ v X≤K*F X:=by
    filter_upwards [hρ] with X hX
    obtain ⟨U,V,hh⟩:=hX.2
    have hr:=source_radius_exact X B (ρ X) hX.1 U V hh
    have h2:0<2*ρ X:=mul_pos (by norm_num) hX.1
    unfold ordinaryCost F
    rw [hr]
    have hφ:0≤phiRadial (2*ρ X):=div_nonneg h2.le (Real.sinh_pos_iff.mpr h2).le
    refine ⟨mul_nonneg (mul_nonneg hK hφ) (screenEnergy_nonneg _ _ _ _),?_⟩
    calc
      _≤K*(complementaryWeight σ (2*ρ X))*screenEnergy n γ X v:=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (phi_le_complementary σ _ hσ h2) hK)
          (screenEnergy_nonneg n γ X v)
      _=_:=by ring
  have hJ:Integrable (fun X=>K*F X) μ:=hFμ.const_mul _
  have hO:Integrable (ordinaryCost n γ ρ v) μ:=hJ.mono' hmeas (by
    filter_upwards [hdom] with X hx
    rw [Real.norm_of_nonneg hx.1]
    exact hx.2)
  refine ⟨hO,?_⟩
  calc
    _≤∫X,K*F X ∂μ:=integral_mono_ae hO hJ (by filter_upwards [hdom] with X hx;exact hx.2)
    _=K*(∫X,F X ∂μ):=integral_const_mul _ _
    _≤K*(C/((n:ℝ)+1)*‖v‖^2):=mul_le_mul_of_nonneg_left hBμ hK
    _=_:=by unfold K ordinaryPrice;ring

theorem actual_green_source_price_from_complementary {I : Type*} [Fintype I] (a c d : ℕ) (γ : ℝ)
    (B : Frame) (bin : Finset ℕ) (f : L2C)
    (F G : ∀ b : ℕ, SrcTag a b c d → Fin (b+1) → I → L2C)
    (hG : ∀ b t y, Orthonormal ℂ (G b t y)) (μ : Measure Frame) (ρ : Frame → ℝ)
    (hμ:μ≤screenHaar)
    (hρ : ∀ᵐ X ∂μ, 0 < ρ X ∧ ∃ U V : SU2compact, X⁻¹*B=embed U*cartanFrame (2*ρ X)*embed V)
    (hS : AEStronglyMeasurable (fun X => sourceScalarAt a c d γ X B bin f F G) μ)
    (σ Ca Cc:ℝ)(hσ:0<σ)(hσ1:σ<1)
    (ha:PriorComplementaryFrame a γ σ Ca)(hc:PriorComplementaryFrame c γ σ Cc):
    Integrable (fun X => sourceScalarAt a c d γ X B bin f F G) μ ∧
    (∫ X, ‖sourceScalarAt a c d γ X B bin f F G‖ ∂μ) ≤
      Real.sqrt (2*(1+Real.log ((a+c+d+1:ℕ):ℝ))) *
      (Real.sqrt (directFramePrice a (ordinaryPrice a Ca) * ‖f‖^2) *
       Real.sqrt (directFramePrice c (ordinaryPrice c Cc) *
         ∑ b ∈ actualSourceColors a c d bin, ∑ t : SrcTag a b c d,
           ∑ y : Fin (b+1), ∑ i : I, ‖F b t y i‖^2)) :=
  actual_green_source_price_direct a c d γ B bin f F G hG μ ρ hμ hρ hS (ordinaryPrice a Ca) (ordinaryPrice c Cc)
    (actual_ordinaryCost_from_complementary a γ σ Ca hσ hσ1 B μ ρ hμ hρ ha)
    (actual_ordinaryCost_from_complementary c γ σ Cc hσ hσ1 B μ ρ hμ hρ hc)

#print axioms actual_green_source_price_from_complementary

#print axioms actual_ordinaryCost_from_complementary
end
end LQG.SpinFoam.Edge
