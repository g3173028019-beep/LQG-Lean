import LQG.Continuum.MeasuredFaceEscape
/-! One actual occupied strand per admitted face keeps *all* Haar corner
caps, while the remaining spin-half occupation gives strict UV damping.
Separating the strands is crucial on an unbounded joint field space. -/
noncomputable section
open Finset Real
namespace LQG.Continuum.BoostRadial
open BoostJet HanFace CenterResidue Transfer LQG.SpinFoam
theorem mode_major (g:ℝ)(i:ℕ)(xs:List Frame):‖mode g i xs‖ ≤ major xs:=
 mode_scaled (major_range _).1.le (word_scaled g (Nat.succ_pos i) xs)
theorem occupied_cap {A:ℕ}(N:Occupation A)(hs:N∈states A)(g:ℝ)(xs:List Frame):
 ‖∏i:Fin A,(mode g i xs)^(N i).val‖ ≤ major xs:=by
  simp only [norm_prod,norm_pow]
  calc _ ≤ ∏i:Fin A,(major xs)^(N i).val:=prod_le_prod₀ (fun _ _=>by positivity)
         (fun i _=>pow_le_pow_left₀ (norm_nonneg _) (mode_major g _ _) _)
       _ ≤ _:=by rw [prod_pow_eq_pow_sum];exact pow_le_of_le_one (major_range _).1.le (major_range _).2 (occupied hs)
theorem combine_strands {m:ℕ}(N:Occupation (3*m+1))(hs:N∈states (3*m+1))(g:ℝ)(a:Frame)(xs:List Frame):
 ‖∏i:Fin (3*m+1),(mode g i (a::xs))^(N i).val‖ ≤ 
 (2*major (a::xs))*(dampingWord (rDist a))^(N 0).val:=by
  let c:=dampingWord (rDist a)
  have C:1/2 ≤ c:=(by norm_num [CenterResidue.rate,tilt]:1/2 ≤ CenterResidue.rate).trans (le_max_right _ _)
  have cp:0 ≤ c:=by linarith
  have M:0 ≤ major (a::xs):=(major_range _).1.le
  cases eq:(N 0).val with
  | zero=>simpa only [eq,pow_zero,mul_one] using (occupied_cap N hs g (a::xs)).trans (by linarith :major (a::xs) ≤ 2*major (a::xs))
  | succ d=>
    rw [Fin.prod_univ_succ,norm_mul,norm_pow,norm_prod,eq,pow_succ]
    have E:=first_mode g a xs
    have P:‖mode g 0 (a::xs)‖^d ≤ c^d:=pow_le_pow_left₀ (norm_nonneg _) (E.trans (le_max_left _ _)) d
    have Q: ∏i:Fin (3*m),‖mode g (Fin.succ i).val (a::xs)^(N i.succ).val‖ ≤ 1:=by
      apply prod_le_one₀ (fun _ _=>norm_nonneg _);intro i _
      rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) (mode_bound _ _ _)
    calc _ ≤ c^d*major (a::xs):=(mul_le_of_le_one_right (by positivity) Q).trans
          (mul_le_mul P (mode_major g 0 _) (norm_nonneg _) (pow_nonneg cp _))
         _ ≤ _:=by rw [pow_succ];nlinarith [mul_nonneg (mul_nonneg (pow_nonneg cp d) M) (show 0 ≤ 2*c-1 by linarith)]
theorem retained_decay {t:ℝ}(ht:t∈band){m:ℕ}(hm:1  ≤  m)(g:ℝ)(a:Frame)(xs:List Frame):
 ‖faceIntegral (3*m+1) (t^3/4) g (a::xs)‖  ≤ 
 major (a::xs)*((2*Angular.momentBound)*(dampingWord (rDist a))^m):=by
  let c:=dampingWord (rDist a)
  have C:0 ≤ c:=(cap_range _).1.le.trans (le_max_left ..)
  have H:1 ≤ c*tilt:=by
    have e:=mul_le_mul_of_nonneg_right (le_max_right (capR (rDist a)) CenterResidue.rate) (show 0 ≤ tilt by norm_num [tilt])
    simpa [c,dampingWord,CenterResidue.rate,tilt] using e
  have A:3 ≤ 3*m+1:=by omega
  have M:0 ≤ 2*major (a::xs):=mul_nonneg (by norm_num) (major_range _).1.le
  apply (mean_abs A (band_switch ht).1 (fun i=>mode g i (a::xs))).trans
  calc _  ≤  HanFace.mean (t^3/4) (3*m+1) (fun n=>(2*major (a::xs)*c^m)*tilt^(Angular.loss n)):=by
         apply mean_mono_on A (band_switch ht).1;intro n hn
         apply (combine_strands n hn g a xs).trans
         rw [mul_assoc (2*major (a::xs)) (c^m)];apply mul_le_mul_of_nonneg_left _ M
         have e:(n 0).val+Angular.loss n=m:=Nat.add_sub_of_le (Angular.half_cap hn)
         calc _ ≤ c^(n 0).val*(c*tilt)^(Angular.loss n):=le_mul_of_one_le_right (pow_nonneg C _) (one_le_pow₀ H)
              _=_:=by rw [mul_pow,←mul_assoc,←pow_add,e]
       _ ≤ _:=by
         rw [mean_scale]
         calc _ ≤ (2*major (a::xs)*c^m)*Angular.momentBound:=mul_le_mul_of_nonneg_left (Angular.loss_moment hm ht) (mul_nonneg M (pow_nonneg C _))
              _=_:=by ring
#print axioms retained_decay
end LQG.Continuum.BoostRadial
