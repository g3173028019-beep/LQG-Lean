import LQG.Continuum.AngularCharacters
/-! A quantitative estimate for the *full finite response*, not just its
Hessian: near either SU(2) center the entire stack is a spin-half Gaussian
core times its center amplitude, up to bounded excitation/depletion errors. -/
noncomputable section
open Real Polynomial
open scoped BigOperators
namespace LQG.Continuum.Angular
open HanFace Transfer

def phase {A:ℕ} (b:Bool) (n:Occupation A) : ℝ := if b then (-1)^energy n else 1
def orient (b:Bool) (x:ℝ) := if b then -x else x
def widthBound (l:ℝ) := excitationBound l/6 + depletion l/6

theorem packet_oriented {A:ℕ} (n:Occupation A) (b:Bool) (x:ℝ) :
    packet n (orient b x)=phase b n*packet n x := by cases b <;> simp [orient,phase,packet_center]

theorem mean_sub {A:ℕ} (l:ℝ) (f g:Occupation A→ℝ) :
    mean l A (fun n=>f n-g n)=mean l A f-mean l A g := by
  simp only [mean,moment,sub_mul,Finset.sum_sub_distrib,sub_div]

theorem abs_mean {A:ℕ} (hA:3≤A) {l:ℝ} (hl:0<l) (f:Occupation A→ℝ) :
    |mean l A f|≤mean l A (fun n=>|f n|) := by
  unfold mean moment
  rw [abs_div,abs_of_pos (positive_partition hl hA)]
  apply div_le_div_of_nonneg_right _ (positive_partition hl hA).le
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  apply Finset.sum_congr rfl;intro n _;rw [abs_mul,abs_of_pos (positive_weight hl n)]

private theorem highBudget_tail {m:ℕ} (n:Occupation (3*m+1)) :
    highBudget n=∑ i:Fin (3*m),(cas (i.val+2):ℝ)*((n i.succ).val:ℝ) := by
  simp [highBudget,Fin.sum_univ_succ,Fin.val_succ,Nat.succ_eq_add_one]

private theorem half_le {m:ℕ} {n:Occupation (3*m+1)} (hn:n∈states (3*m+1)) :
    (n 0).val≤m := by
  have h := Finset.single_le_sum (s:=Finset.univ) (f:= fun i:Fin (3*m+1)=>(n i).val*cas (i.val+1))
    (fun _ _=>Nat.zero_le _) (Finset.mem_univ (0:Fin (3*m+1)))
  have hc := (Finset.mem_filter.mp hn).2.2
  change _ ≤ energy n at h
  have hi : cas ((0:Fin (3*m+1)).val+1)=3 := rfl
  rw [hi] at h;omega

theorem stack_core {m:ℕ} {n:Occupation (3*m+1)} (hn:n∈states (3*m+1)) (u:ℝ) :
    |packet n (cos u) - cos u^m|≤
      (u^2/6)*highBudget n+(u^2/2)*((m:ℝ)-halfOcc (by omega) n) := by
  let h:=(n 0).val
  let J:Fin (3*m)→ℝ := fun i =>factor (i.val+2) (cos u) ^ (n i.succ).val
  have hJ (i:Fin (3*m)) : |J i|≤1 := by
    dsimp [J];rw [abs_pow];exact pow_le_one₀ (abs_nonneg _) (normalized_bounds _ u).1
  have hp : packet n (cos u) = cos u^h*(∏i:Fin (3*m),J i) := by
    simp [packet,Fin.prod_univ_succ,factor_one,h,J,Fin.val_succ,Nat.succ_eq_add_one]
  have hh : |(∏i:Fin (3*m),J i)-1|≤u^2/6*highBudget n := by
    apply (product_diff _ J (fun i _=>hJ i)).trans
    rw [highBudget_tail,Finset.mul_sum]
    apply Finset.sum_le_sum;intro i _
    apply (pow_diff (normalized_bounds (i.val+2) u).1 (n i.succ).val).trans
    have ht:=mul_le_mul_of_nonneg_left (normalized_bounds (i.val+2) u).2 (Nat.cast_nonneg (n i.succ).val)
    linarith only [ht]
  have hc : |cos u^h|≤1 := by rw [abs_pow];exact pow_le_one₀ (abs_nonneg _) (abs_cos_le_one u)
  have hm : h≤m := half_le hn
  have hdel : |cos u^(m-h)-1|≤((m:ℝ)-h)*(u^2/2) := by
    have hcos : |cos u-1|≤u^2/2 := by rw [abs_of_nonpos (sub_nonpos.mpr (cos_le_one u))];linarith [one_sub_sq_div_two_le_cos (x:=u)]
    have h_a := (pow_diff (abs_cos_le_one u) (m-h)).trans (mul_le_mul_of_nonneg_left hcos (Nat.cast_nonneg _))
    simpa [Nat.cast_sub hm] using h_a
  have hw : halfOcc (by omega:0<3*m+1) n=(h:ℝ) := rfl
  rw [hw,hp]
  calc _ ≤ |cos u^h*(∏i:Fin (3*m),J i)-cos u^h|+|cos u^h-cos u^m| := abs_sub_le _ _ _
       _ ≤ _ := by
         apply add_le_add
         · rw [show cos u^h*(∏i:Fin (3*m),J i)-cos u^h=cos u^h*((∏i:Fin (3*m),J i)-1) by ring,abs_mul]
           exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans hh
         · have hpow : cos u^m=cos u^h*cos u^(m-h) := by rw [←pow_add];congr 1;omega
           rw [hpow,show cos u^h-cos u^h*cos u^(m-h)= -(cos u^h*(cos u^(m-h)-1)) by ring,abs_neg,abs_mul,mul_comm (u^2/2)]
           exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans hdel

theorem face_core {m:ℕ} (hm:1≤m) {l:ℝ} (hl:0<l) (hs:(9:ℝ)^3<(4:ℝ)^8*l^5) (b:Bool) (u:ℝ) :
    |(face l (3*m+1)).eval (orient b (cos u))/(face l (3*m+1)).eval 1 -
       cos u^m*((face l (3*m+1)).eval (orient b 1)/(face l (3*m+1)).eval 1)|≤
        u^2*widthBound l := by
  let A:=3*m+1
  have hA : 3≤A := by dsimp [A];omega
  have hf (k:ℕ) : factor k 1=1 := by simp [factor,show (k:ℝ)+1≠0 by positivity]
  have hp (n:Occupation A) : packet n 1=1 := by simp [packet,hf]
  have hw (n:Occupation A) : |phase b n|=1 := by cases b <;> simp [phase,abs_pow]
  simp_rw [face_as_mean,packet_oriented,hp,mul_one]
  rw [←mean_scale,←mean_sub]
  apply (abs_mean hA hl _).trans
  have h := mean_mono_on hA hl (f:=fun n:Occupation A=>|phase b n*packet n (cos u)-cos u^m*phase b n|)
    (g:= fun n=>u^2/6*highBudget n+u^2/2*((m:ℝ)-halfOcc (by omega:0<A) n)) (by
      intro n hn
      rw [show phase b n*packet n (cos u)-cos u^m*phase b n=phase b n*(packet n (cos u)-cos u^m) by ring,abs_mul,hw,one_mul]
      exact stack_core hn u)
  apply h.trans
  rw [mean_add,mean_scale,mean_scale,mean_sub,mean_const hA hl]
  have high:=expected_high_budget hA hl hs
  have H:= (half_condensate hA hl hs).2
  have H' : (A:ℝ)=3*(m:ℝ)+1 := by dsimp [A];push_cast;ring
  have half : (m:ℝ)-mean l A (halfOcc (by omega))≤depletion l/3 := by rw [H'] at H;linarith
  have ha:=mul_le_mul_of_nonneg_left high (show 0≤u^2/6 by positivity)
  have hh:=mul_le_mul_of_nonneg_left half (show 0≤u^2/2 by positivity)
  unfold widthBound;linarith only [ha,hh]
#print axioms stack_core
#print axioms face_core
end LQG.Continuum.Angular
