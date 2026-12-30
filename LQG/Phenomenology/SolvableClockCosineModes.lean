import LQG.Phenomenology.SolvableClockKGWeight

/-! # Exponential harmonics in the actual volume-transfer cosine response
Unlike a fixed spectrally positive-frequency matrix element, a cosine
readout adds both orientations. Each even moment has a convergent
image expansion with imaginary frequency n and a sign fixed by k²→−n².
The weight of every image will therefore depend on the physical volume
mode polynomial at −n², not at the Lorentzian continuum threshold zero. -/
namespace LQG.Phenomenology.ClockReturn.Quadrature
open Real Complex Filter Set MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section

def evenPair (m:ℕ)(s:ℝ)(j:ℤ):ℂ:=(((2*(j:ℂ)+1)*(π:ℂ)+I*(s:ℂ))^(2*m+4))⁻¹

theorem weighted_poles_summable (m:ℕ)(s:ℝ):Summable (momentPole m s):=by
  apply (odd_sum.summable.div_const (π^4)).of_norm_bounded
  intro j
  have hl:1≤ladder j:=by unfold ladder;nlinarith [Real.two_le_pi,Nat.cast_nonneg (α:=ℝ) j,mul_nonneg pi_pos.le (Nat.cast_nonneg (α:=ℝ) j)]
  have h:ladder j≤‖frequency j s‖:=by rw [←freq_re j s];exact Complex.re_le_norm _
  calc ‖momentPole m s j‖=1/‖frequency j s‖^(m+4):=by simp [momentPole,one_div]
       _ ≤ 1/‖frequency j s‖^4:=one_div_le_one_div_of_le (by positivity [(ladder_pos j).trans_le h]) (pow_le_pow_right₀ (hl.trans h) (by omega))
       _ = ‖kernelTerm s j‖:=by simp [kernelTerm]
       _ ≤ _:=kernel_bound _ _

theorem even_lattice (m:ℕ)(s:ℝ):((momentAmp (2*m) s).re:ℂ)=8*((2*m+3).factorial:ℂ)*∑'j:ℤ,evenPair m s j:=by
  have hp (n:ℕ):evenPair m s (n:ℤ)=conj (momentPole (2*m) s n):=by
    unfold evenPair momentPole frequency ladder;push_cast
    simp only [map_inv₀,map_pow,map_sub,map_mul,map_add,map_one,map_ofNat,map_natCast,Complex.conj_I,Complex.conj_ofReal]
    congr 2;ring
  have hn (n:ℕ):evenPair m s (-(n+1):ℤ)=momentPole (2*m) s n:=by
    unfold evenPair momentPole frequency ladder;push_cast
    rw [show (2*(-((n:ℂ)+1))+1)*(π:ℂ)+I*(s:ℂ)= -((π:ℂ)*(2*(n:ℂ)+1)-I*(s:ℂ)) by ring]
    simp only [show 2*m+4=2*(m+2) by omega,pow_mul,neg_sq]
  have H:=(weighted_poles_summable (2*m) s).hasSum
  have hi:=HasSum.of_nat_of_neg_add_one (f:=evenPair m s) ((Complex.hasSum_conj'.mpr H).congr_fun hp) (H.congr_fun hn)
  rw [moment_expansion,hi.tsum_eq,add_comm (conj _) (∑'n:ℕ,momentPole (2*m) s n),Complex.add_conj]
  simp [Complex.mul_re,Complex.mul_im];ring

theorem scaled_even_lattice (m:ℕ)(s:ℝ)(j:ℤ):
    (2*(π:ℂ))^(2*m+4)*evenPair m s j=1/(zPoint s+(j:ℂ))^(2*m+4):=by
  have h:(2*(π:ℂ))≠0:=mul_ne_zero (by norm_num) (by exact_mod_cast pi_ne_zero)
  have hx:((2*(j:ℂ)+1)*(π:ℂ)+I*(s:ℂ))=(2*(π:ℂ))*(zPoint s+j):=by
    unfold zPoint;push_cast;field_simp [show (π:ℂ)≠0 by exact_mod_cast pi_ne_zero];ring
  unfold evenPair;rw [hx,mul_pow (2*(π:ℂ)) (zPoint s+j),mul_inv];field_simp [pow_ne_zero (2*m+4) h]

theorem even_q_modes (m:ℕ){s:ℝ}(hs:0<s):((momentAmp (2*m) s).re:ℂ)=
    8*(-1:ℂ)^m*∑'n:ℕ,(n:ℂ)^(2*m+3)*(-(Real.exp (-s):ℂ))^n:=by
  let z:UpperHalfPlane:=⟨zPoint s,imag_point hs⟩
  have h:=EisensteinSeries.qExpansion_identity (k:=2*m+3) (by omega) z
  change (∑' j:ℤ,1/(zPoint s+(j:ℂ))^(2*m+4))= ((-2*(π:ℂ)*I)^(2*m+4)/(2*m+3).factorial)*∑'n:ℕ,(n:ℂ)^(2*m+3)*(Complex.exp (2*(π:ℂ)*I*zPoint s))^n at h
  rw [q_point] at h;simp_rw [←scaled_even_lattice,tsum_mul_left] at h
  let C:ℂ:=(2*(π:ℂ))^(2*m+4)
  have hc:C≠0:=pow_ne_zero _ (mul_ne_zero (by norm_num) (by exact_mod_cast pi_ne_zero))
  have ih:(-I)^(2*m+4)=(-1:ℂ)^m:=by rw [pow_add,pow_mul];norm_num
  have hh:(-2*(π:ℂ)*I)^(2*m+4)=C*(-1)^m:=by rw [show -2*(π:ℂ)*I=(2*(π:ℂ))*(-I) by ring,mul_pow,ih]
  rw [hh] at h;change C*_=_ at h
  have hf:((2*m+3).factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero _
  rw [even_lattice]
  field_simp [hf,hc] at h;linear_combination 8*h

end
end LQG.Phenomenology.ClockReturn.Quadrature
#print axioms LQG.Phenomenology.ClockReturn.Quadrature.even_q_modes
