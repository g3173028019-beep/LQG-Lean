import LQG.Continuum.HanPhysicalTimeSpectrum
/-! Each true even-clock partition is a power sum of the SAME
Hermitian transfer. Its log per time step is decreasing with every
increase of the even period (not just period doubling). The argument
does not use a uniform dimension bound or one-step positivity. -/
noncomputable section
open Finset Matrix
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar HanReflect
theorem moment_antitone {J:Type*}[Fintype J](x:J→ℝ){u v:ℕ}(up:0<u)(uv:u ≤ v):
 (∑i,|x i|^v)^u ≤ (∑i,|x i|^u)^v:=by
  classical
  let Z:=∑i,|x i|^u;have z0:0 ≤ Z:=sum_nonneg fun i _=>pow_nonneg (abs_nonneg _) _
  by_cases e:(univ:Finset J).Nonempty
  · obtain ⟨j,_,maxi⟩:=exists_max_image (univ:Finset J) (fun j=>|x j|) e
    let R:=|x j|;have r0:0 ≤ R:=abs_nonneg _
    have rj(i:J):|x i| ≤ R:=maxi i (mem_univ _)
    have peak:R^u ≤ Z:=single_le_sum (f:=fun i=>|x i|^u) (fun i _=>pow_nonneg (abs_nonneg _) _) (mem_univ j)
    let k:=v-u;have vu:v=u+k:=by dsimp [k];omega
    have bound(k:ℕ):(∑i,|x i|^(u+k)) ≤ Z*R^k:=by
      simp only [pow_add];change _ ≤ (∑i,|x i|^u)*R^k
      rw [sum_mul];apply sum_le_sum;intro i _
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (rj i) k) (pow_nonneg (abs_nonneg _) _)
    rw [vu];change _ ≤ Z^(u+k)
    calc _ ≤ (Z*R^k)^u:=pow_le_pow_left₀ (sum_nonneg fun i _=>pow_nonneg (abs_nonneg _) _) (bound k) u
         _=Z^u*(R^u)^k:=by rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm k u]
         _ ≤ Z^u*Z^k:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg r0 _) peak k) (pow_nonneg z0 _)
         _=_:=by rw [pow_add]
  · have ee:(univ:Finset J)=∅:=not_nonempty_iff_eq_empty.mp e
    have vp:=up.trans_le uv
    simp only [ee,sum_empty,zero_pow up.ne',zero_pow vp.ne',le_refl]
variable {S:Type*}[Fintype S][AddCommGroup S]
theorem physical_even_clock_order (D:Fin 3→S){A:ℕ}(ha:3 ≤ A){l:ℝ}(lp:0<l)(g:ℝ){a b:ℕ}(ab:a ≤ b):
 ((partitionAt D A l g (2*(b+1)) (by omega)).re)^(2*(a+1)) ≤
 ((partitionAt D A l g (2*(a+1)) (by omega)).re)^(2*(b+1)):=by
  obtain ⟨d,x,L⟩:=finite_time_spectrum D ha lp g
  have E(c:ℕ):(partitionAt D A l g (2*(c+1)) (by omega)).re=∑i,|x i|^(2*(c+1)):=by
    rw [L,Complex.ofReal_re];apply sum_congr rfl;intro i _;rw [pow_mul,pow_mul,sq_abs]
  rw [E,E];exact moment_antitone x (by omega) (by omega)
#print axioms physical_even_clock_order
end LQG.Continuum.HanBulk

