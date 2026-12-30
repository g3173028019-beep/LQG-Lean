import LQG.Canonical.SingleLoopJacobi
/-! Full graph-preserving scalar-clock radicand of Zhang--Lewandowski--Li--Ma
1904.07046v2, Eqs. (17),(27)--(37). One must symmetrize the SUM of
raw Euclidean T and the Lorentzian multiplier, not add a Lorentzian
term after taking the Euclidean square root. For any (unrotated)
Wilson coefficients the identity below is pointwise, before any
possible convergence issue. Units absorb the common overall factor. -/
namespace LQG.Canonical.SingleLoop.FullForm
noncomputable section
open Finset
def L(n:ℕ):ℝ:=Real.sqrt (spin n*(spin n+1))
def lor(x:ℕ→ℂ)(n:ℕ):ℂ:=(L n:ℂ)*x n
def lam(β:ℝ):ℝ:=1+β^2
def R(β:ℝ)(x:ℕ→ℂ)(n:ℕ):ℂ:=realPart x n+(lam β:ℂ)*lor x n
def fullRaw (β:ℝ)(x:ℕ→ℂ)(n:ℕ):ℂ:=raw x n+(lam β:ℂ)*lor x n
def Td(β:ℝ)(x:ℕ→ℂ)(n:ℕ):ℂ:=transpose x n+(lam β:ℂ)*lor x n
def q(β:ℝ)(x:ℕ→ℂ)(n:ℕ):ℝ:=‖R β x n‖^2+‖imagPart x n‖^2
theorem symm_form(β:ℝ)(x:ℕ→ℂ)(n:ℕ):
    (‖fullRaw β x n‖^2+‖Td β x n‖^2)/2=q β x n:=by
  simp only [fullRaw,Td,q,R,realPart,imagPart,Complex.sq_norm]
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.div_ofNat_re,Complex.div_ofNat_im,neg_mul,Complex.neg_re,Complex.neg_im,
    Complex.I_mul_re,Complex.I_mul_im]
  ring
theorem L_ge(n:ℕ):spin n≤L n:=by
  have s:0≤ spin n:=by unfold spin;positivity
  have h:=Real.sq_sqrt (show 0≤ spin n*(spin n+1) by positivity)
  have p:=Real.sqrt_nonneg (spin n*(spin n+1))
  unfold L;nlinarith
theorem hop_left(n:ℕ):hop n≤3*L n:=by
  have h:=L_ge n;unfold hop
  have s:1/2≤ spin n:=by unfold spin;linarith [Nat.cast_nonneg (α:=ℝ) n]
  linarith
theorem hop_right(n:ℕ):hop (n+1)≤3*L (n+2):=by
  apply le_trans _ (hop_left (n+2));unfold hop spin;push_cast;linarith
theorem imag_succ(x:ℕ→ℂ)(n:ℕ):imagPart x (n+1)=
    -Complex.I*((hop n:ℂ)*x n-(hop (n+1):ℂ)*x (n+2)):=by
  simp only [imagPart,raw,transpose,applyFirst,up,dn,hop,
    Complex.ofReal_add,Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_ofNat]
  unfold spin;push_cast;ring
theorem real_succ(x:ℕ→ℂ)(n:ℕ):realPart x (n+1)=
    (3/4:ℂ)*(x n+x (n+2)):=by rw [real_part];simp [jac,applyFirst];ring
theorem imag0(x:ℕ→ℂ):imagPart x 0=Complex.I*(hop 0:ℂ)*x 1:=by
  simp [imagPart,raw,transpose,applyFirst,hop,up,dn,spin];ring
theorem real0(x:ℕ→ℂ):realPart x 0=(3/4:ℂ)*x 1:=by rw [real_part];norm_num [jac,applyFirst]
theorem norm_plus_sq(u v:ℂ):‖u+v‖^2≤2*(‖u‖^2+‖v‖^2):=by
  have k:=sq_le_sq' (show -(‖u‖+‖v‖)≤ ‖u+v‖ by linarith [norm_nonneg u,norm_nonneg v,norm_nonneg (u+v)]) (norm_add_le u v)
  nlinarith [sq_nonneg (‖u‖-‖v‖)]
theorem imag_bound(x:ℕ→ℂ)(n:ℕ):‖imagPart x (n+1)‖^2≤
    18*(‖lor x n‖^2+‖lor x (n+2)‖^2):=by
  rw [imag_succ,norm_mul,norm_neg,Complex.norm_I,one_mul,sub_eq_add_neg]
  apply le_trans (norm_plus_sq _ _)
  simp only [norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hop_pos _),lor,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have a:|L n|=L n:=abs_of_nonneg (Real.sqrt_nonneg _)
  have b:|L (n+2)|=L (n+2):=abs_of_nonneg (Real.sqrt_nonneg _)
  rw [a,b]
  have ha:=mul_le_mul_of_nonneg_right (hop_left n) (norm_nonneg (x n))
  have hb:=mul_le_mul_of_nonneg_right (hop_right n) (norm_nonneg (x (n+2)))
  have ha':=(sq_le_sq₀ (mul_nonneg (hop_pos n).le (norm_nonneg _))
    (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _) : 0≤3*L n) (norm_nonneg _))).mpr ha
  have hb':=(sq_le_sq₀ (mul_nonneg (hop_pos (n+1)).le (norm_nonneg _))
    (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _) : 0≤3*L (n+2)) (norm_nonneg _))).mpr hb
  nlinarith
theorem real_bound(x:ℕ→ℂ)(n:ℕ):‖realPart x (n+1)‖^2≤
    (9/8)*(‖x n‖^2+‖x (n+2)‖^2):=by
  rw [real_succ,norm_mul,norm_div];norm_num
  nlinarith [norm_plus_sq (x n) (x (n+2))]
#print axioms symm_form
#print axioms imag_bound
#print axioms real_bound
end
end LQG.Canonical.SingleLoop.FullForm
