import LQG.SpinFoam.PairedBoosterProfile
import LQG.SpinFoam.RadialHaarBochner

/-! Integrated noncompact, four-link positive paired observable. Upper rate
O((2j+1)^(-3/2)) for every fixed real γ. A matched lower bound at γ=0
comes from the actual spinor integral, not a saddle-point assumption. -/
namespace LQG.SpinFoam.Magnetic
open MeasureTheory Real Finset Set Filter LightlikePort
open scoped Topology
noncomputable section

def pairedArea(γ:ℝ)(n:ℕ):ℝ:=∫R in Ioi (0:ℝ),pairedProfile γ n R

theorem pair_meas(γ:ℝ)(n:ℕ):Measurable (pairedProfile γ n):=by
  have m:Measurable (fun R:ℝ=>magneticMass γ R n):=Finset.measurable_fun_sum _ (fun k _=>(transfer_rapidity_meas γ n k).norm.pow_const 2)
  exact (Real.continuous_sinh.measurable.pow_const 2).mul ((m.div_const _).pow_const 2)

theorem shell_estimate (γ A:ℝ){n:ℕ}(a:0<A)(bd:∀R,0 ≤ R → radialReturn γ n R ≤ A):
    let d:=spinDim n;let δ:=identityWidth n
    IntegrableOn (pairedProfile γ n) (Ioi 0) ∧
      (∫R in Ioc (0:ℝ) δ,pairedProfile γ n R) ≤ pairedArea γ n ∧
       pairedArea γ n ≤ (A+A^2)*δ^3:=by
  let d:=spinDim n;let δ:=identityWidth n;let f:=pairedProfile γ n
  have dp:0<d:=by unfold d spinDim;positivity
  have de:0<δ:=inv_pos.mpr (Real.sqrt_pos.mpr dp)
  have s:δ^2=d⁻¹:=by unfold δ identityWidth;rw [inv_pow,Real.sq_sqrt dp.le]
  have c(R:ℝ)(h:0<R):f R ≤ A/d ∧ f R ≤ (A^2/d^2)*R^(-2:ℝ):=by
    obtain ⟨u,v⟩:=four_profile_cap γ R A n h (bd R h.le);refine ⟨u,v.trans_eq ?_⟩
    rw [Real.rpow_neg h.le,Real.rpow_two];ring
  have pos(x:ℝ):0 ≤ f x:=by unfold f pairedProfile;positivity
  have M: AEStronglyMeasurable f (volume.restrict (Ioc 0 δ)) := (pair_meas γ n).aestronglyMeasurable
  have E:∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) δ),f x ≤ A/d:=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx;exact (c x hx.1).1
  have near:IntegrableOn f (Ioc 0 δ):=(integrableOn_const (C:=A/d) (s:=Ioc (0:ℝ) δ)).mono' M
    (E.mono fun x hx=>by simpa [Real.norm_of_nonneg (pos x)] using hx)
  have E':∀ᵐ x ∂volume.restrict (Ioi δ),f x ≤ (A^2/d^2)*x^(-2:ℝ):=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx;exact (c x (de.trans hx)).2
  have P:= (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) de).const_mul (A^2/d^2)
  have far:IntegrableOn f (Ioi δ):=P.mono' (pair_meas γ n).aestronglyMeasurable
    (E'.mono fun x hx=>by simpa [Real.norm_of_nonneg (pos x)] using hx)
  have N:=integral_mono_ae near (integrableOn_const (C:=A/d) (s:=Ioc (0:ℝ) δ)) E
  have F:=integral_mono_ae far P E'
  have plus:pairedArea γ n=(∫R in Ioc 0 δ,f R)+(∫R in Ioi δ,f R):=by
    unfold pairedArea;rw [←Ioc_union_Ioi_eq_Ioi de.le,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi near far]
  refine ⟨by rw [←Ioc_union_Ioi_eq_Ioi de.le];exact near.union far,?_,?_⟩
  · rw [plus];exact le_add_of_nonneg_right (integral_nonneg pos)
  · rw [plus]
    apply (add_le_add N F).trans_eq
    change (∫_ in Ioc (0:ℝ) δ,A/d)+(∫R in Ioi δ,(A^2/d^2)*R^(-2:ℝ))=(A+A^2)*δ^3
    rw [setIntegral_const,integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) de]
    rw [show (-2:ℝ)+1= -1 by norm_num,Real.rpow_neg_one]
    simp [measureReal_def,ENNReal.toReal_ofReal de.le,smul_eq_mul]
    rw [div_eq_mul_inv,←s,show A^2/d^2=A^2*(d⁻¹)^2 by ring,←s];field_simp <;> ring

theorem paired_four_upper (γ:ℝ):∃C:ℝ,0<C ∧ ∀ᶠ n:ℕ in atTop,pairedArea γ n ≤ C*(identityWidth n)^3:=by
  obtain ⟨A,ap,b⟩:=bounded_radial_flux γ
  exact ⟨A+A^2,by positivity,b.mono (fun _ h=>(shell_estimate γ A ap h).2.2)⟩

theorem paired_four_lower :∀ᶠ n:ℕ in atTop,(Real.exp (-1/2)^4/3)*(identityWidth n)^3 ≤ pairedArea 0 n:=by
  obtain ⟨A,ap,b⟩:=bounded_radial_flux 0
  filter_upwards [b] with n h
  let δ:=identityWidth n
  have d:0<δ:=by unfold δ identityWidth spinDim;positivity
  have V:=shell_estimate 0 A ap h
  have i:IntegrableOn (pairedProfile 0 n) (Ioc 0 δ):=V.1.mono_set (fun _ hx=>hx.1)
  have I:IntegrableOn (fun x:ℝ=>Real.exp (-1/2)^4*x^2) (Ioc 0 δ):=(continuous_const.mul (continuous_id.pow 2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have M:=integral_mono_ae I i (by filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx;exact four_profile_core n hx.1.le hx.2)
  apply le_trans _ (M.trans V.2.1)
  rw [←intervalIntegral.integral_of_le d.le,intervalIntegral.integral_const_mul,integral_pow];simp [δ];apply le_of_eq;ring

#print axioms paired_four_upper
#print axioms paired_four_lower
end
end LQG.SpinFoam.Magnetic
