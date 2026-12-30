import LQG.SpinFoam.MagneticBetaVariance
import LQG.SpinFoam.MagneticPhaseLoss

/-! The genuine EPRL magnetic return at any real Immirzi parameter.
Combines a controlled compensated phase in the original β-integral and
its exact variance. The estimate is uniform in the K-type weight k. -/
namespace LQG.SpinFoam.Magnetic
open Real Set MeasureTheory Filter LQG.Continuum.BoostJet
noncomputable section

theorem dephased_transfer {n k:ℕ}(hk:k ≤ n)(γ:ℝ){r:ℝ}(hr:0 ≤ r)(h1:r ≤ 1):
   (Real.cosh r^(n+2))⁻¹-lossFactor (γ*n) r/((n:ℝ)+3) ≤ ‖magneticTransfer γ r n k‖:=by
  let a:=magneticCenter n k hk;let u:=phaseRemoval (γ*n) r a
  let C:ℝ:=(Real.cosh r^(n+2))⁻¹;let L:=lossFactor (γ*n) r
  have lp:0 ≤ L:=by unfold L lossFactor;positivity
  have iL:IntegrableOn (fun t=>C*base n k t-L*centeredSquare n k hk t) (Ioi (0:ℝ)):=
    ((base_int hk).const_mul C).sub ((centered_square_int hk).const_mul L)
  have iR:IntegrableOn (fun t=>u*magIntegrand γ r n k t) (Ioi (0:ℝ)):=(mag_integrable γ r hk).const_mul u
  have e(t:ℝ)(ht:0<t):C*base n k t-L*centeredSquare n k hk t ≤ (u*magIntegrand γ r n k t).re:=by
    have b:0 ≤ base n k t:=by unfold base;positivity
    have H:=mul_le_mul_of_nonneg_left (centered_kernel_lower n (γ*n) hr h1 a (LQG.Continuum.BoostJet.angular t)) b
    rw [magnetic_factor γ r ht.le,show u*((base n k t:ℂ)*K n (γ*n) r (LQG.Continuum.BoostJet.angular t))=
        (base n k t:ℂ)*(u*K n (γ*n) r (LQG.Continuum.BoostJet.angular t)) by ring,Complex.re_ofReal_mul]
    change _ ≤ base n k t*(phaseRemoval (γ*n) r a*K n (γ*n) r (LQG.Continuum.BoostJet.angular t)).re
    apply le_trans _ H;apply le_of_eq;unfold centeredSquare;dsimp only [C,L,a];ring
  have raw:=integral_mono_ae iL iR.re (by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht;exact e t ht)
  have h:=mul_le_mul_of_nonneg_left raw (by positivity : 0 ≤ (n:ℝ)+1)
  change ((n:ℝ)+1)*(∫t in Ioi (0:ℝ),C*base n k t-L*centeredSquare n k hk t) ≤
     ((n:ℝ)+1)*(∫t in Ioi (0:ℝ),(u*magIntegrand γ r n k t).re) at h
  have b:((n:ℝ)+1)*(∫t in Ioi (0:ℝ),base n k t)=1:=by simpa [moment,momentDensity] using moment_zero hk
  have variance:=centered_variance hk
  have bd:((n:ℝ)+1)*(∫t in Ioi (0:ℝ),centeredSquare n k hk t) ≤ 1/((n:ℝ)+3):=by
    rw [variance];gcongr;linarith [sq_nonneg (magneticCenter n k hk).val]
  rw [integral_sub (μ:=volume.restrict (Ioi (0:ℝ))) ((base_int hk).const_mul C) ((centered_square_int hk).const_mul L),integral_const_mul,integral_const_mul] at h
  have Re:((n:ℝ)+1)*(∫t in Ioi (0:ℝ),(u*magIntegrand γ r n k t).re)=(u*magneticTransfer γ r n k).re:=by
    have e':(∫t in Ioi (0:ℝ),(u*magIntegrand γ r n k t).re)=(∫t in Ioi (0:ℝ),u*magIntegrand γ r n k t).re:=integral_re iR
    rw [e',integral_const_mul,magneticTransfer]
    rw [show u*(((n:ℂ)+1)*(∫t in Ioi (0:ℝ),magIntegrand γ r n k t))=(((n:ℝ)+1:ℝ):ℂ)*(u*(∫t in Ioi (0:ℝ),magIntegrand γ r n k t)) by push_cast;ring,Complex.re_ofReal_mul]
  rw [Re] at h
  have U:‖u‖=1:=Complex.norm_exp_ofReal_mul_I _
  apply le_trans _ ((Complex.re_le_norm (u*magneticTransfer γ r n k)).trans_eq (by rw [norm_mul,U,one_mul]))
  change C-L/((n:ℝ)+3) ≤ _
  have B:=mul_le_mul_of_nonneg_left bd lp
  rw [show L*(1/((n:ℝ)+3))=L/((n:ℝ)+3) by ring] at B
  apply le_trans _ h
  calc C-L/((n:ℝ)+3) ≤ C-L*(((n:ℝ)+1)*∫t in Ioi (0:ℝ),centeredSquare n k hk t) :=sub_le_sub_left B C
       _ = C*(((n:ℝ)+1)*(∫t in Ioi (0:ℝ),base n k t))-L*(((n:ℝ)+1)*∫t in Ioi (0:ℝ),centeredSquare n k hk t):=by rw [b,mul_one]
       _ = _:=by ring

theorem cosh_weight_lower(n:ℕ)(r:ℝ):
    1-((n:ℝ)+2)*r^2/2 ≤ (Real.cosh r^(n+2))⁻¹:=by
  have P:=pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq r) (n+2)
  rw [←Real.exp_natCast_mul] at P
  have H:=inv_le_inv₀ (Real.exp_pos _) (pow_pos (Real.cosh_pos _) _) |>.mpr P
  rw [←Real.exp_neg] at H
  apply le_trans _ H
  have E:=Real.add_one_le_exp (-((n+2:ℕ):ℝ)*(r^2/2));push_cast at E ⊢
  convert E using 1 <;> ring

def coherencePenalty(γ:ℝ):ℝ:=1+γ^2*angularRate^2

theorem magnetic_layer_loss {n k:ℕ}(hk:k ≤ n)(γ:ℝ){r:ℝ}(hr:0 ≤ r)(h1:r ≤ 1):
    1-coherencePenalty γ*((n:ℝ)+2)*r^2 ≤ ‖magneticTransfer γ r n k‖:=by
  apply le_trans _ (dephased_transfer hk γ hr h1)
  have nr:0 ≤ (n:ℝ):=Nat.cast_nonneg _
  have d:0 < (n:ℝ)+3:=by positivity
  have a:(n:ℝ)^2/((n:ℝ)+3) ≤ (n:ℝ)+2:=by rw [div_le_iff₀ d];nlinarith
  have b:=mul_le_mul_of_nonneg_left a (show 0 ≤ γ^2*angularRate^2*r^2/8 by positivity)
  have eq:lossFactor (γ*n) r/((n:ℝ)+3)=(γ^2*angularRate^2*r^2/8)*((n:ℝ)^2/((n:ℝ)+3)):=by unfold lossFactor;ring
  rw [eq];unfold coherencePenalty
  nlinarith [cosh_weight_lower n r,mul_nonneg (sq_nonneg r) (by positivity:0 ≤ (n:ℝ)+2),mul_nonneg (by positivity : 0 ≤ γ^2*angularRate^2*r^2) (by positivity : 0 ≤ (n:ℝ)+2)]

#print axioms dephased_transfer
#print axioms magnetic_layer_loss
end
end LQG.SpinFoam.Magnetic
