import LQG.Continuum.HaarScaling
/-! Han (35): retain the exponentially narrow condensate Gaussian
in the error rather than replacing |cos θ|^{n_half} by 1. This is
necessary before integrating on a whole compact SU₂ hemisphere. -/
noncomputable section
open Real Finset
namespace LQG.Continuum.Angular
open HanFace Transfer CenterResidue
def softDamping (u:ℝ):ℝ:=max |cos u| (100/101)
theorem retained_core {m:ℕ}{n:Occupation (3*m+1)}(hn:n∈states (3*m+1))(u:ℝ):
 |packet n (cos u)-cos u^m| ≤ |cos u|^(n 0).val * (u^2*((loss n:ℝ)+1)):=by
  let h:=(n 0).val;let d:=loss n
  let J:Fin (3*m)→ℝ:=fun i=>factor (i.val+2) (cos u)^(n i.succ).val
  let E:=∑i:Fin (3*m),(n i.succ).val*cas (i.val+2)
  have eq:energy n=3*h+E:=by simp only [energy,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,h,E,cas];ring
  have room:h+d=m:=Nat.add_sub_of_le (half_cap hn)
  have budget:E ≤ 3*d+1:=by have cap:energy n ≤ 3*m+1:=(mem_filter.mp hn).2.2;omega
  have hJ(i:Fin (3*m)):|J i| ≤ 1:=by rw [show |J i|=|factor (i.val+2) (cos u)|^(n i.succ).val from abs_pow ..];exact pow_le_one₀ (abs_nonneg _) (normalized_bounds _ u).1
  have prod:packet n (cos u)=cos u^h*∏i,J i:=by simp [packet,Fin.prod_univ_succ,factor_one,h,J,Fin.val_succ,Nat.succ_eq_add_one]
  have high:|((∏i,J i)-1)| ≤ u^2/6*(E:ℝ):=by
    apply (product_diff _ J (fun i _=>hJ i)).trans
    dsimp only [E];push_cast;rw [mul_sum];apply sum_le_sum;intro i _
    have q:=(pow_diff (normalized_bounds (i.val+2) u).1 (n i.succ).val).trans (mul_le_mul_of_nonneg_left (normalized_bounds (i.val+2) u).2 (Nat.cast_nonneg _))
    exact q.trans_eq (by push_cast [cas];ring)
  have lo:|cos u^d-1| ≤ (d:ℝ)*(u^2/2):=by
    apply (pow_diff (abs_cos_le_one u) d).trans;apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [abs_of_nonpos (sub_nonpos.mpr (cos_le_one u))];linarith only [one_sub_sq_div_two_le_cos (x:=u)]
  have e:|((∏i,J i)-cos u^d)| ≤ u^2*((d:ℝ)+1):=by
    have h:=abs_sub_le (∏i,J i) 1 (cos u^d)
    rw [abs_sub_comm 1] at h
    have eb:(E:ℝ) ≤ 3*(d:ℝ)+1:=by exact_mod_cast budget
    linarith only [h,high,lo,mul_le_mul_of_nonneg_left eb (sq_nonneg u),sq_nonneg u]
  rw [prod,show cos u^m=cos u^h*cos u^d by rw [←pow_add,room],←mul_sub,abs_mul,abs_pow]
  exact mul_le_mul_of_nonneg_left e (pow_nonneg (abs_nonneg _) _)
private theorem tilt_slack (d:ℕ):((d:ℝ)+1)*(101/100:ℝ)^d ≤ 101*tilt^d:=by
  have h:=one_add_mul_le_pow (a:=(1/101:ℝ)) (by norm_num) d
  have q:(d:ℝ)+1 ≤ 101*(102/101:ℝ)^d:=by norm_num at h ⊢;linarith
  have p:=mul_le_mul_of_nonneg_right q (pow_nonneg (by norm_num:(0:ℝ) ≤ 101/100) d)
  rw [mul_assoc,←mul_pow] at p;convert p using 2 <;>norm_num [tilt]
theorem retained_packet {m:ℕ}{n:Occupation (3*m+1)}(hn:n∈states (3*m+1))(u:ℝ):
 |packet n (cos u)-cos u^m| ≤ (101*u^2*softDamping u^m)*tilt^loss n:=by
  let s:=softDamping u
  have p:0 ≤ s:=(abs_nonneg _).trans (le_max_left ..)
  have q:1 ≤ s*(101/100):=by have h:s≥100/101:=le_max_right ..;linarith
  let h:=(n 0).val;let d:=loss n
  have room:h+d=m:=Nat.add_sub_of_le (half_cap hn)
  have swap:|cos u|^h ≤ s^m*(101/100)^d:=calc
    _ ≤ s^h:=pow_le_pow_left₀ (abs_nonneg _) (le_max_left ..) _
    _ ≤ s^h*(s*(101/100))^d:=le_mul_of_one_le_right (pow_nonneg p _) (one_le_pow₀ q)
    _ = _:=by rw [mul_pow,←mul_assoc,←pow_add,room]
  have e:=mul_le_mul_of_nonneg_right swap (show 0 ≤ u^2*((d:ℝ)+1) by positivity)
  have b:=mul_le_mul_of_nonneg_left (tilt_slack d) (show 0 ≤ u^2*s^m by positivity)
  exact (retained_core hn u).trans (by dsimp only [s,h,d] at e b;linarith only [e,b])
#print axioms retained_packet
end LQG.Continuum.Angular
