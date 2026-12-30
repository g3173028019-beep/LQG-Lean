import LQG.Phenomenology.SolvableClockSubleadingKernel

/-! # Error estimates on the scale √N log⁵(4N)
The growing scale can be applied to the true compact-window remainder and to
the entire in-phase clock amplitude, before combining coherent readouts. -/
namespace LQG.Phenomenology.ClockReturn.Front
open LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.DensityWeyl LQG.Phenomenology.DensityVolume LQG.Phenomenology.ClockReturn.Site
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

def fifthScale(n:ℕ):ℝ:=siteWeight n*centerTime n^5

private theorem cap(n:ℕ){j:ℕ}(hj:j≤n+1):centerTime j≤4*budget n:=by
  unfold centerTime;apply (Real.log_le_sub_one_of_pos (by positivity)).trans;unfold budget;push_cast;have h: (j:ℝ)≤n+1:=by exact_mod_cast hj
  linarith only [h]

private theorem kill_shape {q:ℝ}(h0:0≤q)(h1:q<1)(m:ℕ):
    Tendsto (fun n=>budget n^m*centerTime n^5*q^n) atTop (𝓝 0):=by
  apply squeeze_zero (fun n=>by positivity [budget_one n,center_positive n]) _
    (show Tendsto (fun n=>(4:ℝ)^5*(budget n^(m+5)*q^n)) atTop (𝓝 0) by simpa using (polynomial_cutoff h0 h1 (m+5)).const_mul ((4:ℝ)^5))
  intro n
  calc _≤budget n^m*(4*budget n)^5*q^n:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (center_positive n).le (cap n (Nat.le_succ n)) 5) (pow_nonneg (by unfold budget;positivity) m)) (pow_nonneg h0 n)
       _=_:=by rw [pow_add];ring

theorem fifth_real(s:ℝ):Tendsto (fun n=>fifthScale n*(transition 0 n s).re) atTop (𝓝 0):=by
  let q:=(rapid s)^2
  have hq: q<1:=by rw [show q=(Real.tanh (s/2))^2 by rw [←rapid_tanh]];exact Real.tanh_sq_lt_one _
  have h(m:ℕ):=kill_shape (sq_nonneg (rapid s)) hq m
  have H:=(((h 2).const_mul (2*(1-q)^2)).add ((h 1).const_mul ((1-q)*(-9+7*q)))).add ((h 0).const_mul ((1-q)*(10-6*q)))
  simp only [mul_zero,add_zero] at H
  apply H.congr;intro n
  rw [cosine_all_volumes,show (rapid s)^(2*n)=q^n from pow_mul _ _ _];unfold fifthScale
  rw [show siteWeight n*centerTime n^5*(siteWeight n*(1-(rapid s)^2)*q^n*((2*(n:ℝ)+1)-(2*(n:ℝ)+3)*(rapid s)^2))=
    siteWeight n^2*centerTime n^5*((1-(rapid s)^2)*q^n*((2*(n:ℝ)+1)-(2*(n:ℝ)+3)*(rapid s)^2)) by ring,real_weight_square]
  unfold budget q;ring

theorem fifth_error {s U:ℝ}(hs:0≤s)(hU:s<U)(U1:1≤U):
    Tendsto (fun n=>fifthScale (n+1)*windowError n s U) atTop (𝓝 0):=by
  let q:=rapid (U+s);let K:=32*U+8+8*s
  have q0:0≤q:=le_of_lt (rapid_pos (by linarith))
  have K0:0≤K:=by unfold K;linarith
  have major(n:ℕ):fifthScale (n+1)≤(4:ℝ)^5*budget n^6:=by
    have w:siteWeight (n+1)≤budget n:=by apply (weight_le _).trans;unfold budget;push_cast;linarith
    calc _ ≤ budget n*(4*budget n)^5 := mul_le_mul w (pow_le_pow_left₀ (center_positive _).le (cap n (j:=n+1) le_rfl) 5) (pow_nonneg (center_positive _).le 5) (by unfold budget;positivity)
         _=_:=by ring
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _=>norm_nonneg _) _ (show Tendsto (fun n=>(4^5*K)*(budget n^10*q^n)) atTop (𝓝 0) by simpa using (polynomial_cutoff q0 (below_one _) 10).const_mul ((4:ℝ)^5*K))
  intro n;rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0≤fifthScale (n+1) by unfold fifthScale;exact mul_nonneg (LQG.Phenomenology.DensityWeyl.weight_pos (n+1)).le (pow_nonneg (center_positive (n+1)).le 5))]
  calc _≤(4^5*budget n^6)*(K*budget n^4*q^n):=mul_le_mul (major n) (error_estimate n hs hU U1) (abs_nonneg _) (by positivity)
       _=_:=by ring

end
end LQG.Phenomenology.ClockReturn.Front
#print axioms LQG.Phenomenology.ClockReturn.Front.fifth_real
#print axioms LQG.Phenomenology.ClockReturn.Front.fifth_error
