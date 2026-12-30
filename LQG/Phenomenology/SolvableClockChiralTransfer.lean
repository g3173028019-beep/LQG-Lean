import LQG.Phenomenology.SolvableClockMomentDomain

/-! # Oscillatory transfer along the full real scalar-momentum axis
The threshold disk estimate loses the oscillation for large real k.
The variables F±ikU instead grow at order |Im k|/N per site; the entire
remaining defect is summable O((|k|+|k|²)/N²). -/
namespace LQG.Phenomenology.ClockReturn.Dirichlet
open LQG.Phenomenology.QuantumDensity Complex
noncomputable section

def chiral (u k:ℂ)(n:ℕ):ℂ:=F k n+u*U k n
def pair (u k:ℂ)(n:ℕ):ℝ:=max ‖chiral u k n‖ ‖chiral (-u) k n‖

theorem pair_neg (u k:ℂ)(n:ℕ):pair (-u) k n=pair u k n:=by simp [pair,max_comm]
theorem pair_nonneg (u k:ℂ)(n:ℕ):0≤pair u k n:=(norm_nonneg _).trans (le_max_left _ _)
theorem resolve_components (u k:ℂ)(n:ℕ):
    ‖F k n‖≤pair u k n ∧ ‖u*U k n‖≤pair u k n:=by
  have h1:=le_max_left ‖chiral u k n‖ ‖chiral (-u) k n‖
  have h2:=le_max_right ‖chiral u k n‖ ‖chiral (-u) k n‖
  have hf:=norm_add_le (chiral u k n) (chiral (-u) k n)
  have hu:=norm_sub_le (chiral u k n) (chiral (-u) k n)
  rw [show chiral u k n+chiral (-u) k n=2*F k n by unfold chiral;ring,norm_mul,Complex.norm_ofNat] at hf
  rw [show chiral u k n-chiral (-u) k n=2*(u*U k n) by unfold chiral;ring,norm_mul,Complex.norm_ofNat] at hu
  unfold pair;constructor <;> linarith

theorem chiral_step {u k:ℂ}(hu:u^2= -k^2)(n:ℕ):
    chiral u k (n+1)=(1+u/((n:ℝ)+1:ℝ))*(chiral u k n) -
      (u*F k n/2+k^2*(u*U k n))/((((n:ℝ)+1:ℝ):ℂ)*(edge (n+1):ℂ)):=by
  unfold chiral;rw [position_step,current_step]
  have hp:(((n:ℝ)+1:ℝ):ℂ)≠0:=by exact_mod_cast (show (n:ℝ)+1≠0 by positivity)
  have hN:(n:ℂ)+1≠0:=by simpa using hp
  have hB:(edge (n+1):ℂ)≠0:=by exact_mod_cast (edge_pos _).ne'
  push_cast;field_simp [hN,hB]
  unfold edge;push_cast;linear_combination (-(2*(n:ℂ)+3)*(U k n))*hu

theorem leading_bound (u:ℂ){N:ℝ}(hN:0<N):
    ‖1+u/(N:ℂ)‖≤1+|u.re|/N+‖u‖^2/N^2:=by
  let v:=u/(N:ℂ)
  have hs:‖1+v‖^2=1+2*v.re+‖v‖^2:=by simp [Complex.sq_norm,Complex.normSq_apply];ring
  have h:‖1+v‖≤1+|v.re|+‖v‖^2:=by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    nlinarith [sq_nonneg (|v.re|+‖v‖^2),le_abs_self v.re,sq_nonneg ‖v‖]
  simpa [v,Complex.div_ofReal_re,abs_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hN,div_pow] using h

theorem chiral_bound {u k:ℂ}(hu:u^2= -k^2)(n:ℕ):
    ‖chiral u k (n+1)‖≤
      (1+|u.re|/((n:ℝ)+1)+(‖u‖^2+‖u‖/2+‖k‖^2)/((n:ℝ)+1)^2)*pair u k n:=by
  let N:ℝ:=(n:ℝ)+1;let M:=pair u k n
  have hN:0<N:=by dsimp [N];positivity
  have hM:0≤M:=pair_nonneg _ _ _
  have hB:N≤edge (n+1):=by unfold N edge;push_cast;linarith
  have hx:=resolve_components u k n
  have hD:‖chiral u k n‖≤M:=le_max_left _ _
  rw [chiral_step hu]
  calc
    _≤ ‖(1+u/(N:ℂ))*chiral u k n‖+
      ‖(u*F k n/2+k^2*(u*U k n))/((N:ℂ)*(edge (n+1):ℂ))‖:=norm_sub_le _ _
    _≤ (1+|u.re|/N+‖u‖^2/N^2)*M+((‖u‖/2+‖k‖^2)*M)/N^2:=by
      rw [norm_mul,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_pos hN,abs_of_pos (edge_pos _)]
      apply add_le_add
      · exact mul_le_mul (leading_bound u hN) hD (norm_nonneg _) (by positivity)
      · apply div_le_div₀ (by positivity) _ (sq_pos_of_pos hN) (by rw [sq];gcongr)
        apply (norm_add_le _ _).trans;rw [norm_div,norm_mul,Complex.norm_ofNat,norm_mul,norm_pow]
        calc _≤‖u‖*M/2+‖k‖^2*M:=by gcongr <;> first | exact hx.1 | exact hx.2
             _=_:=by ring
    _=_:=by unfold N M;ring

theorem oscillatory_step (k:ℂ)(n:ℕ):pair (I*k) k (n+1)≤
    (1+|k.im|/((n:ℝ)+1)+(2*‖k‖^2+‖k‖/2)/((n:ℝ)+1)^2)*pair (I*k) k n:=by
  have h:(I*k)^2= -k^2:=by rw [mul_pow,I_sq];ring
  apply max_le
  · convert! chiral_bound h n using 1;simp <;> ring_nf <;> simp
  · convert! chiral_bound (u:=-(I*k)) (by simpa using h) n using 1
    rw [pair_neg];simp <;> ring_nf <;> simp

end
end LQG.Phenomenology.ClockReturn.Dirichlet
#print axioms LQG.Phenomenology.ClockReturn.Dirichlet.oscillatory_step
