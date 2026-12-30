import LQG.Phenomenology.SolvableClockNormalization
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion

/-! # Orientation-symmetric clock readout on the smallest physical volume
The real quadrature of the positive-frequency first-volume return is the
same-volume matrix element of cos(s√Θ/κ), not the complex return or its
Born probability. Pairing its exact positive poles with the conjugates
gives an integer lattice to which cotangent's q-expansion applies. -/
namespace LQG.Phenomenology.ClockReturn.Quadrature
open Real Complex Filter
open scoped Topology ComplexConjugate
noncomputable section

def paired (s:ℝ)(j:ℤ):ℂ:=1/(((2*(j:ℂ)+1)*(π:ℂ)+I*(s:ℂ))^4)

theorem real_pole_sum (s:ℝ):((clockAmp s).re:ℂ)=48*∑'j:ℤ,paired s j:=by
  have hpos (n:ℕ):paired s (n:ℤ)=conj (kernelTerm s n):=by
    unfold paired kernelTerm frequency ladder;push_cast
    simp only [map_div₀,map_one,map_pow,map_sub,map_mul,Complex.conj_I,Complex.conj_ofReal]
    simp only [map_add,map_one,map_mul,map_ofNat,map_natCast];ring
  have hneg (n:ℕ):paired s (-(n+1):ℤ)=kernelTerm s n:=by
    unfold paired kernelTerm frequency ladder;push_cast;ring
  have hs:= (summed_kernel s).hasSum
  have H:=HasSum.of_nat_of_neg_add_one (f:=paired s)
    ((Complex.hasSum_conj'.mpr hs).congr_fun hpos) (hs.congr_fun hneg)
  rw [H.tsum_eq,add_comm,Complex.add_conj,clock_series]
  simp [Complex.mul_re];ring

def zPoint (s:ℝ):ℂ:=((1/2:ℝ):ℂ)+I*((s/(2*π):ℝ):ℂ)
theorem imag_point {s:ℝ}(hs:0<s):0<(zPoint s).im:=by
  simp only [zPoint,Complex.add_im,Complex.ofReal_im,Complex.I_mul_im,Complex.ofReal_re,zero_add]
  exact div_pos hs (by positivity [pi_pos])

theorem q_point (s:ℝ):Complex.exp (2*(π:ℂ)*I*zPoint s)= -(Real.exp (-s):ℂ):=by
  have hp:(π:ℂ)≠0:=by exact_mod_cast pi_ne_zero
  have ht:2*(π:ℂ)*I*zPoint s=(π:ℂ)*I+(-s:ℝ):=by
    unfold zPoint;push_cast;field_simp [hp];ring_nf;simp;ring
  rw [ht,Complex.exp_add,Complex.exp_pi_mul_I,←Complex.ofReal_exp,neg_one_mul]

theorem scaled_lattice (s:ℝ)(j:ℤ):
    (2*(π:ℂ))^4*paired s j=1/(zPoint s+(j:ℂ))^4:=by
  have hp:(π:ℂ)≠0:=by exact_mod_cast pi_ne_zero
  have hx:((2*(j:ℂ)+1)*(π:ℂ)+I*(s:ℂ))=(2*(π:ℂ))*(zPoint s+j):=by
    unfold zPoint;push_cast;field_simp [hp];ring
  unfold paired;rw [hx,mul_pow];field_simp [hp]

theorem real_q_series {s:ℝ}(hs:0<s):((clockAmp s).re:ℂ)=8*∑'n:ℕ,(n:ℂ)^3*(-(Real.exp (-s):ℂ))^n:=by
  let z:UpperHalfPlane:=⟨zPoint s,imag_point hs⟩
  have h:=EisensteinSeries.qExpansion_identity (k:=3) (by decide) z
  norm_num only [show (3:ℕ)+1=4 by decide,show Nat.factorial 3=6 by decide,Nat.cast_ofNat] at h
  change (∑' j:ℤ,1/(zPoint s+(j:ℂ))^4)= ((-2*(π:ℂ)*I)^4/6)*∑'n:ℕ,(n:ℂ)^3*(Complex.exp (2*(π:ℂ)*I*zPoint s))^n at h
  rw [q_point] at h
  simp_rw [←scaled_lattice,tsum_mul_left] at h
  have hI:(I:ℂ)^4=1:=by norm_num
  rw [show (-2*(π:ℂ)*I)^4=(2*(π:ℂ))^4 by rw [mul_pow,hI,mul_one];ring] at h
  have hC:(2*(π:ℂ))^4≠0:=pow_ne_zero _ (mul_ne_zero (by norm_num) (by exact_mod_cast pi_ne_zero))
  rw [real_pole_sum]
  apply mul_left_cancel₀ hC
  linear_combination 48*h

end
end LQG.Phenomenology.ClockReturn.Quadrature
#print axioms LQG.Phenomenology.ClockReturn.Quadrature.real_q_series
