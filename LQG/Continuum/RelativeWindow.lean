import LQG.Continuum.GlobalAngle
/-! A relative, rather than absolute, control on the exact finite Han face.
Divide out the true macroscopic spin-half power x^m near either center.
The remaining all-spin angular error is uniformly quadratic in the angle,
even for a fixed small angular neighborhood as m tends to infinity. -/
noncomputable section
open Real Polynomial
open scoped BigOperators
namespace LQG.Continuum.Angular
open HanFace Transfer CenterResidue

def excPacket {m:ℕ} (n:Occupation (3*m+1)) (u:ℝ) :=
  ∏i:Fin (3*m),factor (i.val+2) (cos u)^spec n i

theorem exc_factor {m:ℕ} (n:Occupation (3*m+1)) (u:ℝ) :
    Angular.packet n (cos u)=cos u^(n 0).val*excPacket n u:=by
  simp [Angular.packet,excPacket,Fin.prod_univ_succ,factor_one,spec,Fin.val_succ,Nat.succ_eq_add_one]
theorem exc_error {m:ℕ} (n:Occupation (3*m+1)) (u:ℝ) :
    |excPacket n u-1| ≤ (totalEnergy (grades (3*m)) (spec n):ℝ)*u^2/6:=by
  unfold excPacket
  apply (product_diff _ _ (fun i _=>by rw [abs_pow];exact pow_le_one₀ (abs_nonneg _) (normalized_bounds _ _).1)).trans
  unfold totalEnergy grades;push_cast;rw [Finset.sum_mul,Finset.sum_div]
  apply Finset.sum_le_sum;intro i _
  apply (pow_diff (normalized_bounds _ _).1 _).trans
  apply (mul_le_mul_of_nonneg_left (normalized_bounds _ _).2 (Nat.cast_nonneg _)).trans_eq;ring

theorem polynomial_tilt (q:ℕ): (q:ℝ)+1 ≤ 100*(101/100:ℝ)^q:=by
  induction q with
  | zero=>norm_num
  | succ q ih=>
    have hh:1 ≤ (101/100:ℝ)^q:=one_le_pow₀ (by norm_num)
    push_cast;rw [pow_succ];linarith

theorem relative_angle_bound {m:ℕ} {n:Occupation (3*m+1)} (hn:n∈states (3*m+1)) {u:ℝ}
    (hu:(101:ℝ)/102 ≤ cos u):
    |Angular.packet n (cos u)/cos u^m-1| ≤ (100*u^2)*tilt^loss n:=by
  let q:=loss n
  have hx:0<cos u:=by linarith
  have he:= (Finset.mem_filter.mp hn).2.2
  rw [split_cost] at he
  have hm:(n 0).val+q=m:=Nat.add_sub_of_le (half_cap hn)
  have hc:totalEnergy (grades (3*m)) (spec n) ≤ 3*q+1:=by omega
  have hc':(totalEnergy (grades (3*m)) (spec n):ℝ) ≤ 3*(q:ℝ)+1:=by exact_mod_cast hc
  have hdiv:cos u^m=cos u^(n 0).val*cos u^q:=by rw [←pow_add,hm]
  have heq:Angular.packet n (cos u)/cos u^m-1=(excPacket n u-cos u^q)/cos u^q:=by
    rw [exc_factor,hdiv];field_simp [hx.ne']
  have hd:|cos u^q-1| ≤ (q:ℝ)*(u^2/2):=by
    apply (pow_diff (abs_cos_le_one u) q).trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [abs_of_nonpos (sub_nonpos.mpr (cos_le_one _))]
    linarith [one_sub_sq_div_two_le_cos (x:=u)]
  have hJ:=exc_error n u
  have hb:|excPacket n u-cos u^q| ≤ ((q:ℝ)+1)*u^2:=by
    have hb':=abs_sub_le (excPacket n u) 1 (cos u^q)
    rw [abs_sub_comm 1] at hb'
    nlinarith only [hb',hJ,hd,mul_le_mul_of_nonneg_right hc' (sq_nonneg u),sq_nonneg u]
  have hpt:(101/100:ℝ)^q ≤ (tilt*cos u)^q:=by
    apply pow_le_pow_left₀ (by norm_num)
    unfold tilt;linarith
  have hlin:(q:ℝ)+1 ≤ 100*tilt^q*cos u^q:=by
    rw [mul_pow] at hpt
    nlinarith only [polynomial_tilt q,mul_le_mul_of_nonneg_left hpt (show 0 ≤ (100:ℝ) by norm_num)]
  rw [heq,abs_div,abs_of_pos (pow_pos hx q)]
  apply (div_le_iff₀ (pow_pos hx q)).2
  calc _ ≤ ((q:ℝ)+1)*u^2:=hb
       _ ≤ (100*tilt^q*cos u^q)*u^2:=mul_le_mul_of_nonneg_right hlin (sq_nonneg _)
       _ = _:=by dsimp [q];ring

theorem relative_face {m:ℕ} (hm:1 ≤ m) {t:ℝ} (ht:t∈band) (b:Bool) {u:ℝ}
    (hu:(101:ℝ)/102 ≤ cos u):
    |height (t^3/4) m (orient b (cos u))/cos u^m-height (t^3/4) m (orient b 1)|
       ≤ (100*u^2)*momentBound:=by
  let l:=t^3/4
  have hA:3 ≤ 3*m+1:=by omega
  have hl:0<l:=(band_switch ht).1
  have h1 (k:ℕ):factor k 1=1:=by simp [factor,show (k:ℝ)+1≠0 by positivity]
  have hp (n:Occupation (3*m+1)):Angular.packet n 1=1:=by simp [Angular.packet,h1]
  have hw (n:Occupation (3*m+1)):|phase b n|=1:=by cases b <;> simp [phase,abs_pow]
  unfold height
  simp_rw [face_as_mean,packet_oriented,hp,mul_one]
  rw [div_eq_inv_mul,←mean_scale,←mean_sub]
  apply (abs_mean hA hl _).trans
  have hu' (n:Occupation (3*m+1)):|(cos u^m)⁻¹*(phase b n*Angular.packet n (cos u))-phase b n|=
      |Angular.packet n (cos u)/cos u^m-1|:=by
    rw [show (cos u^m)⁻¹*(phase b n*Angular.packet n (cos u))-phase b n=
        phase b n*(Angular.packet n (cos u)/cos u^m-1) by ring,abs_mul,hw,one_mul]
  apply (mean_mono_on hA hl (g:=fun n:Occupation (3*m+1)=>(100*u^2)*tilt^loss n) (fun n hn=>by
     rw [hu'];exact relative_angle_bound hn hu)).trans
  rw [mean_scale]
  exact mul_le_mul_of_nonneg_left (loss_moment hm ht) (by positivity)
#print axioms relative_angle_bound
#print axioms relative_face
end LQG.Continuum.Angular
