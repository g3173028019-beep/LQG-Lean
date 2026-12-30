import LQG.Canonical.SingleLoopFormDomain
/-! Coercivity of the full graph-preserving radicand.  With a finite
bound on its expectation the probability of arbitrarily high spins
is uniformly small; this does not follow from the purely Euclidean
H_I alone. The estimates retain the explicit Immirzi factor. -/
namespace LQG.Canonical.SingleLoop.FullForm
noncomputable section
open Finset
def prev(x:ℕ→ℂ):ℕ→ℂ
  | 0=>0
  | n+1=>x n
def nextc(x:ℕ→ℂ)(n:ℕ):ℂ:=x (n+1)
def mass(x:ℕ→ℂ):ℝ:=∑'n,‖x n‖^2
def energy(β:ℝ)(x:ℕ→ℂ):ℝ:=∑'n,q β x n
theorem prev_sq {x:ℕ→ℂ}(hx:sqsum x):sqsum (prev x):=
  (summable_nat_add_iff (f:=fun n=>‖prev x n‖^2) 1).mp hx
theorem next_sq {x:ℕ→ℂ}(hx:sqsum x):sqsum (nextc x):=
  (summable_nat_add_iff (f:=fun n=>‖x n‖^2) 1).mpr hx
theorem prev_mass {x:ℕ→ℂ}(hx:sqsum x):mass (prev x)=mass x:=by
  unfold mass;rw [(prev_sq hx).tsum_eq_zero_add];simp [prev]
theorem next_mass {x:ℕ→ℂ}(hx:sqsum x):mass (nextc x)≤ mass x:=by
  unfold mass; rw [hx.tsum_eq_zero_add];unfold nextc;linarith [sq_nonneg ‖x 0‖]
theorem real_all(x:ℕ→ℂ)(n:ℕ):‖realPart x n‖^2≤
  (9/8)*(‖prev x n‖^2+‖nextc x n‖^2):=by
  cases n with
  | zero=>rw [real0,norm_mul,norm_div];norm_num [prev,nextc];nlinarith [sq_nonneg ‖x 1‖]
  | succ n=>exact real_bound x n
theorem real_norm {x:ℕ→ℂ}(hx:sqsum x):mass (realPart x)≤9/4*mass x:=by
  have h:= (real_sq hx).tsum_le_tsum (real_all x)
    (((prev_sq hx).add (next_sq hx)).mul_left (9/8))
  rw [tsum_mul_left,((prev_sq hx).tsum_add (next_sq hx))] at h
  change mass (realPart x)≤9/8*(mass (prev x)+mass (nextc x)) at h
  rw [prev_mass hx] at h;linarith [next_mass hx]
theorem point_coercive(β:ℝ)(x:ℕ→ℂ)(n:ℕ):lam β^2*‖lor x n‖^2≤
    2*(q β x n+‖realPart x n‖^2):=by
  have e:R β x n+-realPart x n=(lam β:ℂ)*lor x n:=by unfold R;ring
  have h:=norm_plus_sq (R β x n) (-realPart x n)
  rw [e,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0≤lam β by unfold lam;positivity)] at h
  unfold q;nlinarith only [h,sq_nonneg ‖imagPart x n‖]
theorem coercive(β:ℝ){x:ℕ→ℂ}(hx:sqsum x)(hq:Summable (q β x)):
    lam β^2*mass (lor x)≤2*energy β x+(9/2)*mass x:=by
  have hs:=(sq_iff_lor β hx).mp hq
  have h:=(hs.mul_left (lam β^2)).tsum_le_tsum (point_coercive β x)
    ((hq.add (real_sq hx)).mul_left 2)
  rw [tsum_mul_left,tsum_mul_left,hq.tsum_add (real_sq hx)] at h
  change lam β^2*mass (lor x)≤2*(energy β x+mass (realPart x)) at h
  linarith [real_norm hx]
def weight(N:ℕ):ℝ:=spin N*(spin N+1)
theorem weight_mono(n N:ℕ):weight N≤(L (n+N))^2:=by
  have h:spin N≤ spin (n+N):=by unfold spin;push_cast;linarith [Nat.cast_nonneg (α:=ℝ) n]
  have p:0≤ spin N:=by unfold spin;positivity
  have u:0≤ spin (n+N):=p.trans h
  rw [L,Real.sq_sqrt (mul_nonneg u (by linarith))]
  unfold weight;exact mul_le_mul h (by linarith) (by linarith) u
theorem high_spin_tail(β:ℝ){x:ℕ→ℂ}(hx:sqsum x)(hq:Summable (q β x))(N:ℕ):
    lam β^2*weight N*(∑'n,‖x (n+N)‖^2)≤2*energy β x+(9/2)*mass x:=by
  have hs:=(sq_iff_lor β hx).mp hq
  have xS:=(summable_nat_add_iff (f:=fun n=>‖x n‖^2) N).mpr hx
  have ls:=(summable_nat_add_iff (f:=fun n=>‖lor x n‖^2) N).mpr hs
  have le:∀n, weight N*‖x (n+N)‖^2≤‖lor x (n+N)‖^2:=by
    intro n;rw [lor,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    exact mul_le_mul_of_nonneg_right (weight_mono n N) (sq_nonneg _)
  have h:=(xS.mul_left (weight N)).tsum_le_tsum le ls
  rw [tsum_mul_left] at h
  have d:=hs.sum_add_tsum_nat_add N
  have p:0≤∑i∈range N,‖lor x i‖^2:=sum_nonneg fun _ _=>sq_nonneg _
  have e:weight N*(∑'n,‖x (n+N)‖^2)≤ mass (lor x):=by unfold mass;linarith
  exact (by rw [mul_assoc];exact (mul_le_mul_of_nonneg_left e (sq_nonneg _)).trans (coercive β hx hq))
#print axioms real_norm
#print axioms coercive
#print axioms high_spin_tail
end
end LQG.Canonical.SingleLoop.FullForm
