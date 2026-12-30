import LQG.Canonical.ChildInterlacing
import LQG.Canonical.ThirdConstraintMoment
/-! Exact normalized vacuum spectral residue of the populated
finite refinement. At each nonlinear secular root it is the
inverse slope of the resolvent denominator, and is strictly between
zero and one for nonvanishing Euclidean coupling. -/
namespace LQG.Canonical.ChildOpen
noncomputable section
open Matrix Finset LQG.Canonical.HalfArray LQG.Geometry.ALFinite
open LQG.Geometry.HalfSpinActual (B)
theorem channel_pair (κ:ℝ) (i j:Fin 3) (v w:B→ℂ) (hw:gauss leg w):
    star (child κ i v) ⬝ᵥchild κ j w=if i=j then b2 κ j*(star v ⬝ᵥw) else 0:=by
  unfold child;rw [resolved_self,residual_square]
  by_cases h:i=j
  · rw [if_pos h,if_pos h,magnetic_weight _ _ _ _ hw];rfl
  · rw [if_neg h,if_neg h,dotProduct_zero]
theorem coeff_gram {I:Type} [Fintype I] (a b:ℂ) (v w:I→ℂ):
    star (a •v) ⬝ᵥ(b •w)=(star a*b)*(star v ⬝ᵥw):=by
  simp only [dotProduct,Pi.star_apply,Pi.smul_apply,smul_eq_mul,star_mul,Finset.mul_sum]
  apply sum_congr rfl;intro i _;ring
theorem packet_gram (κ:ℝ) (a b:Amp) (v w:B→ℂ) (hw:gauss leg w):
    star (packet κ v a) ⬝ᵥpacket κ w b=
      (star a.1*b.1+∑k:Fin 3,(star (a.2 k)*b.2 k)*b2 κ k)*(star v ⬝ᵥw):=by
  rw [packet,packet,Function.star_sumElim,sumElim_dotProduct_sumElim,coeff_gram]
  simp only [star_sum,sum_dotProduct,dotProduct_sum,coeff_gram,channel_pair _ _ _ _ _ hw]
  simp [mul_ite,Finset.sum_mul,add_mul,mul_assoc]
namespace InputData
def normalizer(p:InputData)(x:ℝ):ℝ:=1+∑k:Fin 3,p.weight k/(x-p.pole k)^2
theorem eigen_gram (p:InputData) (x:ℝ) (w:B→ℂ) (hw:gauss leg w) (unit:star w ⬝ᵥw=1):
    star (p.eigenstate x w) ⬝ᵥp.eigenstate x w=(p.normalizer x:ℂ):=by
  rw [eigenstate,packet_gram _ _ _ _ _ hw,unit,mul_one]
  simp only [amplitudes,b2,normalizer,weight,star_one,mul_one,Complex.ofReal_add,Complex.ofReal_one,
    Complex.ofReal_sum,star_inv₀,Complex.star_def,Complex.conj_ofReal]
  congr 1;apply sum_congr rfl;intro k _
  push_cast;rw [div_eq_mul_inv,←inv_pow];ring
theorem old_overlap_one (p:InputData) (x:ℝ) (w:B→ℂ) (unit:star w ⬝ᵥw=1):
    star (vacuum w) ⬝ᵥp.eigenstate x w=1:=by
  rw [eigenstate,old_overlap,unit];simp [amplitudes]
theorem derivative (p:InputData) (x:ℝ) (off:∀k,x≠p.pole k):
    HasDerivAt p.secular (p.normalizer x) x:=by
  have t(k:Fin 3):HasDerivAt (fun y:ℝ=>p.weight k/(y-p.pole k)) (-p.weight k/(x-p.pole k)^2) x:=by
    convert (hasDerivAt_const x (p.weight k)).div ((hasDerivAt_id x).sub_const (p.pole k)) (sub_ne_zero.mpr (off k)) using 1 <;>simp <;>rfl
  have s:=HasDerivAt.fun_sum (u:=univ) (fun k (_:k∈(univ:Finset (Fin 3)))=>t k)
  convert ((hasDerivAt_id x).sub_const p.old).sub s using 1
  · rfl
  · simp only [normalizer,neg_div,Finset.sum_neg_distrib,sub_neg_eq_add]
theorem fractional (p:InputData) (x:ℝ) (off:∀k,x≠p.pole k) (hg:p.κ₁≠0):
    0<(p.normalizer x)⁻¹ ∧ (p.normalizer x)⁻¹<1:=by
  have a(k:Fin 3):0<p.weight k/(x-p.pole k)^2:=div_pos (weight_pos p hg k) (sq_pos_of_ne_zero (sub_ne_zero.mpr (off k)))
  have h:1<p.normalizer x:=by simp only [normalizer,Fin.sum_univ_three];linarith only [a 0,a 1,a 2]
  exact ⟨inv_pos.mpr (zero_lt_one.trans h),(inv_lt_one₀ (zero_lt_one.trans h)).mpr h⟩
def vacuumFraction (p:InputData) (x:ℝ) (w:B→ℂ):ℝ:=
  Complex.normSq (star (vacuum w) ⬝ᵥp.eigenstate x w)/(star (p.eigenstate x w) ⬝ᵥp.eigenstate x w).re
theorem reciprocal_slope (p:InputData) (x:ℝ) (off:∀k,x≠p.pole k)
    (w:B→ℂ) (hw:gauss leg w) (unit:star w ⬝ᵥw=1):p.vacuumFraction x w=(deriv p.secular x)⁻¹:=by
  rw [vacuumFraction,old_overlap_one _ _ _ unit,eigen_gram _ _ _ hw unit,(derivative p x off).deriv]
  simp
end InputData
#print axioms packet_gram
#print axioms InputData.fractional
#print axioms InputData.reciprocal_slope
end
end LQG.Canonical.ChildOpen
