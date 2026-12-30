import LQG.Phenomenology.RotatingHorizonMultiplicity
import LQG.Phenomenology.HorizonDiffusiveCrossover

/-! # Two-wall Fourier packet with a genuinely moving external angular spin
For 2n small punctures, an integer J marks the extra exterior insertion.
The character adds sin[(2J+1)θ] in the finite-level Verlinde sum and
changes the spectral normalization from K³ (vacuum) to K² at J=O(K).
This exact finite identity relates the new packet to the already checked
vacuum packet without treating its terms as positive. -/
namespace LQG.Phenomenology.Horizon.Rotation
open LQG.Phenomenology.Horizon LQG.Phenomenology.Horizon.Diffusion
open Real Finset Filter Set
open scoped Topology
noncomputable section

def angularFactor (k J d:ℕ):ℝ:=mode k d (2*J)/(size k*sin (phase k (d+1)))
def rotatingMode (k n J d:ℕ):ℝ:=diffMode k n d*angularFactor k J d

theorem factor_reflect {k d:ℕ}(hd:d≤k)(J:ℕ):angularFactor k J (k-d)=angularFactor k J d:=by
  unfold angularFactor mode;rw [reflected_angle hd,Real.sin_pi_sub]
  rw [show (((2*J:ℕ):ℝ)+1)*(π-phase k (d+1))=(π-(((2*J:ℕ):ℝ)+1)*phase k (d+1))+(J:ℝ)*(2*π) by push_cast;ring,
    Real.sin_add_nat_mul_two_pi,Real.sin_pi_sub]

theorem weighted_pairs (k n J:ℕ)(hn:0<n):
    ∑d∈range (k+1),coreMode k n d*angularFactor k J d=
      2*∑d∈range (k+1),leftMode k n d*angularFactor k J d:=by
  let w:=fun d=>leftMode k n d*angularFactor k J d
  have hr:=sum_range_reflect w (k+1);simp only [Nat.add_sub_cancel] at hr
  calc
    _=∑d∈range (k+1),(w d+w (k-d)):=by
      apply sum_congr rfl;intro d hd;have hd':d≤k:=by have:=mem_range.mp hd;omega
      rw [paired hd' hn];unfold w;rw [factor_reflect hd'];ring
    _=_:=by rw [sum_add_distrib,hr];unfold w;ring

theorem rotating_packet {k J:ℕ}(hk:1≤k)(hJ:2*J≤k)(n:ℕ)(hn:0<n):
    size k^2*((states k (2*n) (2*J):ℝ)/4^n)=4*∑'d:ℕ,rotatingMode k n J d:=by
  have ht (d:ℕ)(hd:d∉range (k+1)):rotatingMode k n J d=0:=by
    have h:k+1≤d:=by simpa using hd
    simp [rotatingMode,diffMode,leftMode,show ¬2*(d+1)<k+2 by omega]
  rw [tsum_eq_sum ht,exact_channels hk hJ,channels_are_amplitudes (by omega :2*J≤k+1),amplitude]
  have he:(∑d∈range (k+1),mode k d 0*mode k d (2*J)*eig k d^(2*n))=
      (4^n*size k)*∑d∈range (k+1),coreMode k n d*angularFactor k J d:=by
    rw [Finset.mul_sum];apply sum_congr rfl;intro d hd
    have hx:=AllSpin.mode_sine_pos (k:=k) (d:=d) (by have:=mem_range.mp hd;omega)
    unfold angularFactor coreMode eig
    rw [show mode k d 0=sin (phase k (d+1)) by simp [mode],mul_pow,show (2:ℝ)^(2*n)=4^n by rw [pow_mul];norm_num]
    field_simp [hx.ne',(size_pos k).ne'] <;> ring
  rw [he,weighted_pairs k n J hn]
  have hm:(∑d∈range (k+1),rotatingMode k n J d)=size k^2*∑d∈range (k+1),leftMode k n d*angularFactor k J d:=by
    rw [Finset.mul_sum];apply sum_congr rfl;intro d _;unfold rotatingMode diffMode;ring
  rw [hm];change size k^2*(2/size k*(4^n*size k*(2*_))/4^n)=_
  field_simp [(size_pos k).ne'] <;> ring

theorem small_angle_denominator {k d:ℕ}(h:2*(d+1)<k+2):1≤size k*sin (phase k (d+1)):=by
  have ha:=alpha_pos d;have hK:=size_pos k;have hp:=pi_pos
  have hphase:=phase_rep k d;have h0:0<phase k (d+1):=hphase ▸ div_pos ha hK
  have hh:(2:ℝ)*((d:ℝ)+1)<(k:ℝ)+2:=by exact_mod_cast h
  have hi:phase k (d+1)≤π/2:=by
    rw [hphase,div_le_div_iff₀ hK (by norm_num)];unfold alpha size;nlinarith [mul_le_mul_of_nonneg_right hh.le hp.le]
  have hs:=mul_le_mul_of_nonneg_left (Real.mul_le_sin h0.le hi) hK.le
  have he:size k*(2/π*phase k (d+1))=2*((d:ℝ)+1):=by rw [hphase];unfold alpha;field_simp [hK.ne',pi_ne_zero]
  rw [he] at hs;linarith [show 0≤(d:ℝ) by positivity]

theorem weighted_majorant {k n d:ℕ}{τ:ℝ}(hτ:0<τ)(hs:τ/2≤(n:ℝ)/(size k)^2)(J:ℕ):
    ‖rotatingMode k n J d‖≤tail τ d:=by
  by_cases h:2*(d+1)<k+2
  · have H:=small_angle_denominator h
    have hb:‖angularFactor k J d‖≤1:=by
      unfold angularFactor;rw [norm_div,Real.norm_eq_abs (size k*_ : ℝ),abs_of_pos (by linarith)]
      apply (div_le_one (by linarith)).mpr;exact (Real.abs_sin_le_one _).trans H
    rw [rotatingMode,norm_mul];exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans (mode_domination hτ hs)
  · have hz:diffMode k n d=0:=by simp [diffMode,leftMode,h]
    simpa [rotatingMode,hz] using (show 0≤tail τ d by unfold tail;positivity)

end
end LQG.Phenomenology.Horizon.Rotation
#print axioms LQG.Phenomenology.Horizon.Rotation.rotating_packet
#print axioms LQG.Phenomenology.Horizon.Rotation.weighted_majorant
