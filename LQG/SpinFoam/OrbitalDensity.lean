import LQG.SpinFoam.CompactPolarMoment
import LQG.SpinFoam.OffShellSuppression

/-! Exact pointwise two-end magnetic averaging of the *pre-oscillatory*
absolute spinor density. The same estimates apply to every boost and real
Barbero–Immirzi parameter. -/
namespace LQG.SpinFoam.Magnetic
open LQG.Kinematics LQG.Kinematics.Graph LightlikePort Laplace
open Complex MeasureTheory Edge
open scoped ComplexConjugate
noncomputable section

abbrev rotations:=SU2×SU2
abbrev rotationMeasure:Measure rotations:=H.prod H

def denom (n:ℕ):ℝ:=(n/2:ℕ)+1
def magneticFactor (n:ℕ):ℝ:=((n:ℝ)+1)/denom n^2
theorem denominator_positive (n:ℕ):0<denom n:=by unfold denom;positivity

theorem factor_bound (n:ℕ):magneticFactor n ≤ 4/((n:ℝ)+1):=by
  have H:((n:ℝ)+1) ≤ 2*denom n:=by unfold denom;exact_mod_cast (show n+1 ≤ 2*(n/2+1) by omega)
  rw [magneticFactor,div_le_div_iff₀ (sq_pos_of_pos (denominator_positive n)) (by positivity)]
  have pos:=denominator_positive n
  nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ (n:ℝ)+1) H]

theorem pairMass_positive (X Y:Frame)(z:ℂ):0 < pairMass X Y z :=by
  rw [pairMass,←frame_length_form,←frame_length_form]
  exact inv_pos.mpr (mul_pos (sizeSq_pos (transport_ne_zero _ (chart_ne z))) (sizeSq_pos (transport_ne_zero _ (chart_ne z))))

theorem unitRay_overlap (a x:Spinor):‖herm (unitRay a) x‖=‖herm a x‖/Real.sqrt (sizeSq a):=by
  simp [unitRay,herm_scale_left,norm_inv,norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),div_eq_mul_inv,mul_comm]

theorem density_orbital (γ:ℝ)(n:ℕ)(X Y:Frame)(x y:Spinor)(z:ℂ):
    ‖chartDensity γ n X Y x (reverseRay y) z‖=pairMass X Y z*
    ‖herm (unitRay (transport X (chart z))) x‖^n*‖herm (unitRay (transport Y (chart z))) y‖^n:=by
  let a:=transport X (chart z);let b:=transport Y (chart z)
  have hA:0 ≤ sizeSq a:=sizeSq_nonneg _
  have hB:0 ≤ sizeSq b:=sizeSq_nonneg _
  simp only [chartDensity,eprlIntegrand,coherentKernel,angular,norm_div,norm_mul,norm_pow,norm_exp_ofReal_mul_I,
    one_mul,dual_inv,herm_swap y (transport _ _),norm_conj,pairMass,←frame_length_form,unitRay_overlap,norm_real]
  change (‖herm a x‖*‖herm b y‖/‖Real.sqrt (sizeSq a*sizeSq b)‖)^n/(‖sizeSq a‖*‖sizeSq b‖)=_
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.norm_of_nonneg hA,Real.norm_of_nonneg hB,Real.sqrt_mul hA]
  simp only [div_pow,mul_pow,div_eq_mul_inv,mul_inv_rev,a,b];ring

theorem density_averaged (γ:ℝ)(n:ℕ)(X Y:Frame){ξ χ:Spinor}(hx:sizeSq ξ=1)(hy:sizeSq χ=1)(z:ℂ):
    (∫g:rotations, ‖chartDensity γ n X Y (act g.1.val ξ) (reverseRay (act g.2.val χ)) z‖ ∂rotationMeasure)
       ≤ pairMass X Y z/denom n^2 :=by
  let a:=unitRay (transport X (chart z));let b:=unitRay (transport Y (chart z))
  let f(g:SU2):=‖herm a (act g.val ξ)‖^n
  let h(g:SU2):=‖herm b (act g.val χ)‖^n
  simp_rw [density_orbital,mul_assoc,integral_const_mul]
  change pairMass X Y z*(∫g:rotations,f g.1*h g.2 ∂H.prod H) ≤ _
  rw [integral_prod_mul]
  have Bf:(∫g,f g ∂H) ≤ 1/denom n:=rotated_polar_bound n (unitRay_norm (transport_ne_zero X (chart_ne _))) hx
  have Bh:(∫g,h g ∂H) ≤ 1/denom n:=rotated_polar_bound n (unitRay_norm (transport_ne_zero Y (chart_ne _))) hy
  apply (mul_le_mul_of_nonneg_left (mul_le_mul Bf Bh (integral_nonneg fun g=>pow_nonneg (norm_nonneg _) _) (by positivity [denominator_positive n])) (pairMass_positive X Y z).le).trans_eq
  ring

#print axioms density_averaged
#print axioms factor_bound
end
end LQG.SpinFoam.Magnetic
