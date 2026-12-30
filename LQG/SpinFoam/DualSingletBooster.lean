import LQG.SpinFoam.PairedPhysicalScaling
import LQG.SpinFoam.PositiveCartanChamber
import LQG.SpinFoam.PhysicalHaarReturn

/-! The normalized identity intertwiner of H_j ⊗ H_j* in the convention
⟨A,B⟩ = Tr(A† B)/(2j+1); its norm is one. Two independent copies at
one Lorentz frame select a genuine four-leg minimal booster. The two
outgoing legs are adjoints, so the convention-dependent common phase
cancels. This does not assert the same bound for other intertwiners. -/
namespace LQG.SpinFoam.Magnetic
open MeasureTheory Real Matrix Filter Set LightlikePort LQG.Kinematics LQG.Kinematics.Graph.Spin
open scoped Matrix Topology
noncomputable section

def singletInner(n:ℕ)(X Y:Matrix (MagIx n) (MagIx n) ℂ):ℂ:=(Xᴴ*Y).trace/(spinDim n:ℂ)
def dualPair(n:ℕ)(M:Matrix (MagIx n) (MagIx n) ℂ):ℂ:=singletInner n 1 (M*1*Mᴴ)
def dualSingletB4(γ:ℝ)(n:ℕ):ℝ:=∫G:Frame,(dressedReturn γ n G/spinDim n)^2 ∂haarC

theorem identity_norm(n:ℕ):singletInner n 1 1=1:=by
  simp [singletInner,spinDim,MagIx,Matrix.trace_one];push_cast
  field_simp
  exact_mod_cast (by positivity : (n:ℝ)+1≠0)
theorem identity_is_singlet(n:ℕ)(U:Matrix (MagIx n) (MagIx n) ℂ)(hu:U*Uᴴ=1):U*1*Uᴴ=1:=by simpa using hu
theorem pair_matrix(n:ℕ)(M:Matrix (MagIx n) (MagIx n) ℂ):dualPair n M=(Mᴴ*M).trace/(spinDim n:ℂ):=by
  simp only [dualPair,singletInner,Matrix.mul_one,Matrix.conjTranspose_one,Matrix.one_mul];rw [trace_mul_comm]
theorem rotated_dual_pair(γ R:ℝ)(n:ℕ)(U V:Matrix (MagIx n) (MagIx n) ℂ)(u:Uᴴ*U=1)(v:V*Vᴴ=1):
    dualPair n (U*boostMatrix γ (R/2) n*V)=↑(magneticMass γ R n/spinDim n):=by
  rw [pair_matrix,two_sided_hs _ _ _ u v,boost_hs,Complex.ofReal_div];rfl

theorem pair_equals_dressed(γ:ℝ)(n:ℕ)(G:Frame)(U V:Matrix (MagIx n) (MagIx n) ℂ)(u:Uᴴ*U=1)(v:V*Vᴴ=1):
    dualPair n (U*boostMatrix γ (groupRapidity G/2) n*V)=↑(dressedReturn γ n G/spinDim n):=by
  rw [rotated_dual_pair _ _ _ _ _ u v,intrinsic_response];rfl

theorem full_group_paired (γ:ℝ)(n:ℕ):dualSingletB4 γ n=4*π^3*pairedArea γ n:=by
  let F:=fun R:ℝ=>(magneticMass γ R n/spinDim n)^2
  have m:Measurable (fun R:ℝ=>magneticMass γ R n):=Finset.measurable_fun_sum _ (fun k _=>(transfer_rapidity_meas γ n k).norm.pow_const 2)
  have f:Measurable F:=(m.div_const _).pow_const 2
  rw [dualSingletB4];simp_rw [intrinsic_response]
  change (∫G:Frame,F (groupRapidity G) ∂haarC)=_
  rw [←integral_map measurable_rapidity.aemeasurable f.aestronglyMeasurable,radial_pushforward,radialHaar,
    integral_withDensity_eq_integral_toReal_smul measurable_radialJac
      (Eventually.of_forall fun R=>ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
  simp only [radialJac,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0≤4*π^3),
     ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]
  simp_rw [mul_assoc (4*π^3)]
  rw [integral_const_mul];rfl

theorem physical_four_leg_rate (γ:ℝ):∃c C:ℝ,0<c ∧ 0<C ∧ ∀ᶠ n:ℕ in atTop,
   c*(identityWidth n)^3 ≤ dualSingletB4 γ n ∧ dualSingletB4 γ n ≤ C*(identityWidth n)^3:=by
  obtain ⟨c,cp,hc⟩:=paired_four_lower_all γ;obtain ⟨C,Cp,hC⟩:=paired_four_upper γ
  refine ⟨4*π^3*c,4*π^3*C,by positivity,by positivity,?_⟩
  filter_upwards [hc,hC] with n h k
  rw [full_group_paired,mul_assoc (4*π^3) c,mul_assoc (4*π^3) C];exact ⟨mul_le_mul_of_nonneg_left h (by positivity),mul_le_mul_of_nonneg_left k (by positivity)⟩

#print axioms rotated_dual_pair
#print axioms pair_equals_dressed
#print axioms full_group_paired
#print axioms physical_four_leg_rate
end
end LQG.SpinFoam.Magnetic
