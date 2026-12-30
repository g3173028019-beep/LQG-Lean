import LQG.Continuum.ClockMidpointHankelFit
import LQG.Continuum.HanThreeClockRigidity
/-! Half-integer-time prediction for Han's signed, pressure-subtracted
SL2 physical boxes. Sample a common genuine even time t0, put T=2t0,
and measure only T,2T,3T,4T,5T. The measured moment determinant
controls an actual NEW box time 3T/2 (not an interpolating observable).
No diagonalization, assumed common Hilbert space or spectral ansatz. -/
noncomputable section
open Filter Real
open scoped Topology NNReal
namespace LQG.Continuum.HanBulk
open ClockMidpoint ClockMidpointFit
/-- Integer measurements M1…M5 correspond to boxClock slots 1,3,5,7,9.
The unmeasured half-time is slot 2. Each slot uses precisely the same
spatial lattice, pressure subtraction, radial measure and cutoff. -/
theorem half_box_window (a b c n m:ℕ)(hm:1≤m){t:ℝ}(tp:0<t)(g:ℝ)(h:ℝ≥0)(pc s p:ℝ)
 (sp:0≤s)(pp:0≤p):
 let Z:=boxClock a b c n m t g h pc
 let gap:=model s p (Z 1) (Z 3) (Z 5) (Z 7)-scale s p*(Z 2)
 0≤gap ∧ p^2*gap≤(p+s^2)*width s p (Z 1) (Z 3) (Z 5) (Z 7) (Z 9):=by
 obtain ⟨L,P,E⟩:=actual_modes a b c n m hm tp g h pc
 dsimp only
 simpa only [E] using measured L s p sp pp P

private theorem parameters (a b c d:ℝ)(D:D2 a b c≠0):
 let u:=(a*d-b*c)/(D2 a b c)
 let v:=(b*d-c^2)/(D2 a b c)
 Q0 a b c u v=0 ∧ Q1 b c d u v=0:=by
 dsimp only
 have h:a*c-b^2≠0:=D
 unfold Q0 Q1 D2
 constructor <;> field_simp [h] <;> ring

/-- Data-only two-sided bound. Inputs D>0, v>0, u+2√v>0 are
checkable directly on the five observed values. The determinant is not
assumed to vanish. If it does vanish, the omitted measurement is U/C. -/
theorem fitted_half_box (a b c n m:ℕ)(hm:1≤m){t:ℝ}(tp:0<t)(g:ℝ)(h:ℝ≥0)(pc:ℝ):
 let Z:=boxClock a b c n m t g h pc
 let D:=D2 (Z 1) (Z 3) (Z 5)
 let u:=((Z 1)*(Z 7)-(Z 3)*(Z 5))/D
 let v:=((Z 3)*(Z 7)-(Z 5)^2)/D
 let p:=Real.sqrt v
 let s:=Real.sqrt (u+2*p)
 let gap:=model s p (Z 1) (Z 3) (Z 5) (Z 7)-scale s p*(Z 2)
 0<D→0<v→0<u+2*p→0≤gap ∧ D*(p^2*gap)≤(p+s^2)*D3 (Z 1) (Z 3) (Z 5) (Z 7) (Z 9):=by
 intro Z D u v p s gap dp vp sp
 obtain ⟨L,P,E⟩:=actual_modes a b c n m hm tp g h pc
 have T(r:ℕ):Z r=SpectralTail.totalPower (r+1) L:=E r
 obtain ⟨A,B⟩:=parameters (Z 1) (Z 3) (Z 5) (Z 7) dp.ne'
 have A':Q0 (SpectralTail.totalPower 2 L) (SpectralTail.totalPower 4 L)
   (SpectralTail.totalPower 6 L) u v=0:=by simpa only [←T 1,←T 3,←T 5] using A
 have B':Q1 (SpectralTail.totalPower 4 L) (SpectralTail.totalPower 6 L)
   (SpectralTail.totalPower 8 L) u v=0:=by simpa only [←T 3,←T 5,←T 7] using B
 have H:=gram_window L s p u v (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) P
     (Real.sq_sqrt sp.le) (Real.sq_sqrt vp.le) A' B'
 have dp':0≤D2 (SpectralTail.totalPower 2 L) (SpectralTail.totalPower 4 L)
   (SpectralTail.totalPower 6 L):=by simpa only [←T 1,←T 3,←T 5] using dp.le
 dsimp only [D,gap]
 simpa only [T] using H dp'

/-- Rank-two fit of LIMITING integer samples forces convergence and
a value of the formerly unmeasured half-clock. We do not postulate its
limit. The trial coefficients need not fit at any finite regulator. -/
theorem midpoint_limit_from_five (a b c n:ℕ→ℕ){t:ℝ}(tp:0<t)(g:ℝ)(h:ℝ≥0)
 (pc:ℕ→ℝ)(M:Fin 5→ℝ)(s p:ℝ)(sp:0<s)(pp:0<p)
 (I:∀i:Fin 5,Tendsto (fun k=>boxClock (a k) (b k) (c k) (n k) k t g h (pc k) (2*i.val+1))
    atTop (𝓝 (M i)))
 (null:width s p (M 0) (M 1) (M 2) (M 3) (M 4)=0):
 Tendsto (fun k=>boxClock (a k) (b k) (c k) (n k) k t g h (pc k) 2)
 atTop (𝓝 (model s p (M 0) (M 1) (M 2) (M 3)/scale s p)):=by
 let Z:=fun k=>boxClock (a k) (b k) (c k) (n k) k t g h (pc k)
 let U:=fun k=>model s p (Z k 1) (Z k 3) (Z k 5) (Z k 7)
 let W0:=fun k=>width s p (Z k 1) (Z k 3) (Z k 5) (Z k 7) (Z k 9)
 let U0:=model s p (M 0) (M 1) (M 2) (M 3)
 let q:=(p+s^2)/p^2
 have ul:Tendsto U atTop (𝓝 U0):=
   (((((I 0).const_mul _).add ((I 1).const_mul _)).add ((I 2).const_mul _)).add (I 3))
 have wl:Tendsto W0 atTop (𝓝 0):=by
   rw [←null]
   exact (((((I 0).const_mul _).add ((I 1).const_mul _)).add ((I 2).const_mul _)).add
     ((I 3).const_mul _)).add (I 4)
 have C:0<scale s p:=by unfold scale;positivity
 have G(k:ℕ)(hk:1≤k):0≤U k-scale s p*Z k 2 ∧
     p^2*(U k-scale s p*Z k 2)≤(p+s^2)*W0 k:=
   half_box_window _ _ _ _ k hk tp g h (pc k) s p sp.le pp.le
 have bottom:Tendsto (fun k=>(U k-q*W0 k)/scale s p) atTop (𝓝 (U0/scale s p)):=by
   simpa using (ul.sub (wl.const_mul q)).div_const (scale s p)
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' bottom (ul.div_const (scale s p))
 · filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
   apply (div_le_iff₀ C).2
   have lim:U k-scale s p*Z k 2≤q*W0 k:=by
     dsimp [q]
     rw [div_mul_eq_mul_div]
     apply (le_div_iff₀ (sq_pos_of_pos pp)).mpr
     simpa only [mul_comm] using (G k hk).2
   linarith only [lim]
 · filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
   apply (le_div_iff₀ C).2
   linarith only [(G k hk).1]
#print axioms half_box_window
#print axioms fitted_half_box
#print axioms midpoint_limit_from_five
end LQG.Continuum.HanBulk
