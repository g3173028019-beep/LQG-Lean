import LQG.SpinFoam.RepairScreenedFullGreen
import LQG.SpinFoam.RepairIntegratedSourceCauchy
import LQG.SpinFoam.RepairScreenedGreenIntegral
import LQG.SpinFoam.VertexRadialBound
namespace LQG.SpinFoam.Edge
open Matrix Finset Complex LightlikePort Magnetic MeasureTheory Filter
open scoped Matrix ComplexConjugate InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 300000

def ordinaryCost(n:ℕ)(γ:ℝ)(ρ:Frame→ℝ)(f:L2C)(X:Frame):ℝ:=
  (32*(1+Real.cosh 1))*phiRadial (2*ρ X)*screenEnergy n γ X f
def directOneCost(n:ℕ)(γ:ℝ)(ρ:Frame→ℝ)(f:L2C)(X:Frame):ℝ:=
  sourceSphericalWeight (ρ X)*inputSq n (magneticInput n γ X f)
def shortFrameScale:ℝ:=64*(1+Real.cosh 1)*Real.exp 1
def directFramePrice(n:ℕ)(A:ℝ):ℝ:=A+shortFrameScale*fullGreenConstant n

lemma source_radius_exact (X B:Frame)(r:ℝ)(hr:0<r)(U V:SU2compact)
    (h:X⁻¹*B=embed U*cartanFrame (2*r)*embed V):
    screenRadius (B⁻¹*X)=2*r:=by
  have hi:(B⁻¹*X)=(X⁻¹*B)⁻¹:=by simp
  unfold screenRadius
  rw [hi,inv_coshDist,h,←cartan_bridge]
  change Real.arcosh (coshDist (SL2C.ofSU2 U*diagR (2*r)*SL2C.ofSU2 V))=2*r
  rw [coshDist_cartan,Real.arcosh_cosh (by positivity)]

lemma directOneCost_energy(n:ℕ)(γ:ℝ)(ρ:Frame→ℝ)(f:L2C)(X:Frame):
    directOneCost n γ ρ f X=sourceSphericalWeight (ρ X)*screenEnergy n γ X f:=by
  unfold directOneCost screenEnergy inputSq magneticInput
  rfl

lemma direct_source_q_majorant(r:ℝ)(hr:0<r):
    sourceSphericalWeight (r/2)≤(32*(1+Real.cosh 1))*phiRadial r+shortFrameScale*screenY 1 r:=by
  have hp:0≤(32*(1+Real.cosh 1))*phiRadial r:=by
    unfold phiRadial
    exact mul_nonneg (by positivity) (div_nonneg hr.le (Real.sinh_pos_iff.mpr hr).le)
  have hg:0≤shortFrameScale*screenY 1 r:=mul_nonneg (by unfold shortFrameScale;positivity) (screenY_nonneg _ _ hr.le)
  by_cases h:r≤1
  · exact (green_short_q_comparison r hr h).trans (le_add_of_nonneg_left hp)
  · unfold sourceSphericalWeight
    rw [show 2*(r/2)=r by ring,if_neg h,add_zero,mul_one]
    exact le_add_of_nonneg_right hg

/-- The actual Green singular frame is now unconditional. The only
remaining form input is the ordinary complementary spherical bound
of the prior analytic w_sigma proof (with its own correct cutoff
constant), NOT an assumed bound on the singular Green frame. -/
theorem actual_direct_frame_price(n:ℕ)(γ:ℝ)(B:Frame)(μ:Measure Frame)(ρ:Frame→ℝ)(A:ℝ)
    (hμ:μ≤screenHaar)
    (hρ:∀ᵐX ∂μ,0<ρ X∧∃U V:SU2compact,X⁻¹*B=embed U*cartanFrame (2*ρ X)*embed V)
    (hOrd:∀f:L2C,Integrable (ordinaryCost n γ ρ f) μ∧
      (∫X,ordinaryCost n γ ρ f X ∂μ)≤A*‖f‖^2)
    (f:L2C):Integrable (directOneCost n γ ρ f) μ∧
      (∫X,directOneCost n γ ρ f X ∂μ)≤directFramePrice n A*‖f‖^2:=by
  let F(X:Frame):ℝ:=screenWeight 1 (B⁻¹*X)*screenEnergy n γ X f
  let O(X:Frame):ℝ:=ordinaryCost n γ ρ f X
  have hf:=actual_centered_Green n γ B f
  have hfI:Integrable F screenHaar:=hf.1
  have hfμ:=hfI.mono_measure hμ
  have ho:=hOrd f
  have hM:Integrable (fun X=>O X+shortFrameScale*F X) μ:=ho.1.add (hfμ.const_mul _)
  have hOrdMeas:Measurable (fun X=>sourceSphericalWeight (screenRadius (B⁻¹*X)/2)):=by
    have hR:Measurable (fun X:Frame=>screenRadius (B⁻¹*X)/2):=
      (screenRadius_measurable.comp (measurable_const.mul measurable_id)).div_const _
    have hW:Measurable sourceSphericalWeight:=by
      have hi:Measurable (fun x:ℝ=>if 2*x≤1 then 1/(2*x) else 0):=
        Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) measurable_const
      unfold sourceSphericalWeight phiRadial
      exact ((measurable_const.mul (show Measurable (fun x:ℝ=>2*x/Real.sinh (2*x)) by fun_prop)).mul (measurable_const.add hi))
    exact hW.comp hR
  have he:directOneCost n γ ρ f=ᵐ[μ] fun X=>sourceSphericalWeight (screenRadius (B⁻¹*X)/2)*screenEnergy n γ X f:=by
    filter_upwards [hρ] with X hX
    obtain ⟨U,V,hUV⟩:=hX.2
    rw [directOneCost_energy,source_radius_exact X B (ρ X) hX.1 U V hUV]
    ring_nf
  have hAe:AEStronglyMeasurable (directOneCost n γ ρ f) μ:=
    (hOrdMeas.mul (screenEnergy_meas n γ f)).aestronglyMeasurable.congr he.symm
  have hDom:∀ᵐX ∂μ,0≤directOneCost n γ ρ f X ∧
     directOneCost n γ ρ f X≤O X+shortFrameScale*F X:=by
    filter_upwards [hρ] with X hX
    obtain ⟨U,V,hUV⟩:=hX.2
    have e:=source_radius_exact X B (ρ X) hX.1 U V hUV
    have hq:=direct_source_q_majorant (2*ρ X) (mul_pos (by norm_num) hX.1)
    rw [show (2*ρ X)/2=ρ X by ring] at hq
    rw [directOneCost_energy]
    refine ⟨mul_nonneg (sourceSphericalWeight_nonneg _ hX.1) (screenEnergy_nonneg _ _ _ _),?_⟩
    have h:=mul_le_mul_of_nonneg_right hq (screenEnergy_nonneg n γ X f)
    unfold O ordinaryCost F screenWeight
    rw [e]
    convert h using 1 <;> ring
  have hI:Integrable (directOneCost n γ ρ f) μ:=hM.mono' hAe (by
    filter_upwards [hDom] with X hx
    rw [Real.norm_of_nonneg hx.1]
    exact hx.2)
  refine ⟨hI,?_⟩
  have hF:∀X:Frame,0≤F X:=fun X=>mul_nonneg (screenWeight_nonneg _ _) (screenEnergy_nonneg _ _ _ _)
  have hFbound:(∫X,F X ∂μ)≤fullGreenConstant n*‖f‖^2:=
    (integral_mono_measure hμ (Eventually.of_forall hF) hfI).trans hf.2
  calc
    _≤∫X,O X+shortFrameScale*F X ∂μ:=
       integral_mono_ae hI hM (by filter_upwards [hDom] with X hX;exact hX.2)
    _= (∫X,O X ∂μ)+shortFrameScale*(∫X,F X ∂μ):=by rw [integral_add ho.1 (hfμ.const_mul _),integral_const_mul]
    _≤A*‖f‖^2+shortFrameScale*(fullGreenConstant n*‖f‖^2):=
      add_le_add ho.2 (mul_le_mul_of_nonneg_left hFbound (by unfold shortFrameScale;positivity))
    _=_:=by unfold directFramePrice;ring

private theorem directStitch {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset α) (f : α → Ω → ℝ) (w : α → ℝ) (P : ℝ)
    (h : ∀ i, Integrable (f i) μ ∧ (∫ X, f i X ∂μ) ≤ P * w i) :
    Integrable (fun X => ∑ i ∈ s, f i X) μ ∧
    (∫ X, ∑ i ∈ s, f i X ∂μ) ≤ P * ∑ i ∈ s, w i := by
  have hi : ∀ i ∈ s, Integrable (f i) μ := fun i _ => (h i).1
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi, Finset.mul_sum]
  exact sum_le_sum fun i _ => (h i).2

/-- The literal source row of the old all-colour pressure, all true
outgoing colors, tags and finite entangled radial probe slots. The
proved full Green singular bound is used, with only the explicitly
separate prior ordinary spherical form price as input. -/
theorem actual_green_source_price_direct {I : Type*} [Fintype I] (a c d : ℕ) (γ : ℝ)
    (B : Frame) (bin : Finset ℕ) (f : L2C)
    (F G : ∀ b : ℕ, SrcTag a b c d → Fin (b+1) → I → L2C)
    (hG : ∀ b t y, Orthonormal ℂ (G b t y)) (μ : Measure Frame) (ρ : Frame → ℝ)
    (hμ:μ≤screenHaar)
    (hρ : ∀ᵐ X ∂μ, 0 < ρ X ∧ ∃ U V : SU2compact, X⁻¹*B=embed U*cartanFrame (2*ρ X)*embed V)
    (hS : AEStronglyMeasurable (fun X => sourceScalarAt a c d γ X B bin f F G) μ)
    (Aa Ac:ℝ)
    (ha:∀v:L2C,Integrable (ordinaryCost a γ ρ v) μ∧(∫X,ordinaryCost a γ ρ v X ∂μ)≤Aa*‖v‖^2)
    (hc:∀v:L2C,Integrable (ordinaryCost c γ ρ v) μ∧(∫X,ordinaryCost c γ ρ v X ∂μ)≤Ac*‖v‖^2):
    Integrable (fun X => sourceScalarAt a c d γ X B bin f F G) μ ∧
    (∫ X, ‖sourceScalarAt a c d γ X B bin f F G‖ ∂μ) ≤
      Real.sqrt (2*(1+Real.log ((a+c+d+1:ℕ):ℝ))) *
      (Real.sqrt (directFramePrice a Aa * ‖f‖^2) *
       Real.sqrt (directFramePrice c Ac *
         ∑ b ∈ actualSourceColors a c d bin, ∑ t : SrcTag a b c d,
           ∑ y : Fin (b+1), ∑ i : I, ‖F b t y i‖^2)) := by
  let P:=directFramePrice c Ac
  have hA(v:L2C):=actual_direct_frame_price a γ B μ ρ Aa hμ hρ ha v
  have hC(v:L2C):=actual_direct_frame_price c γ B μ ρ Ac hμ hρ hc v
  have test (b : ℕ) (t : SrcTag a b c d) (y : Fin (b+1)) (i : I) := hC (F b t y i)
  have all := directStitch (actualSourceColors a c d bin)
    (fun b X => ∑ t : SrcTag a b c d, ∑ y : Fin (b+1), ∑ i : I,
      directOneCost c γ ρ (F b t y i) X)
    (fun b => ∑ t : SrcTag a b c d, ∑ y : Fin (b+1), ∑ i : I, ‖F b t y i‖^2) P
    (fun b => directStitch univ
      (fun t X => ∑ y : Fin (b+1), ∑ i : I, directOneCost c γ ρ (F b t y i) X)
      (fun t => ∑ y : Fin (b+1), ∑ i : I, ‖F b t y i‖^2) P
      (fun t => directStitch univ
        (fun y X => ∑ i : I, directOneCost c γ ρ (F b t y i) X)
        (fun y => ∑ i : I, ‖F b t y i‖^2) P
        (fun y => directStitch univ (fun i => directOneCost c γ ρ (F b t y i))
          (fun i => ‖F b t y i‖^2) P (test b t y))))
  have eq : (fun X => sourceSphericalWeight (ρ X) *
      sourceFullProbeEnergy a c d γ X bin F) =
      (fun X => ∑ b ∈ actualSourceColors a c d bin,
       ∑ t : SrcTag a b c d, ∑ y : Fin (b+1), ∑ i : I, directOneCost c γ ρ (F b t y i) X) := by
    funext X
    simp only [directOneCost, sourceFullProbeEnergy, sourceProbeEnergy, Finset.mul_sum,
      magneticInput_energy]
  rw [← eq] at all
  obtain ⟨hi, hb⟩ := actual_integrated_source_Cauchy a c d γ B bin f F G hG μ ρ
    hρ hS (hA f).1 all.1
  exact ⟨hi, hb.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (Real.sqrt_le_sqrt (hA f).2) (Real.sqrt_le_sqrt all.2)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))⟩

#print axioms actual_direct_frame_price
#print axioms actual_green_source_price_direct
end
end LQG.SpinFoam.Edge
