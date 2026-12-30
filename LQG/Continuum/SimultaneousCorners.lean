import LQG.Continuum.RetainedStrand
/-! A full plaquette keeps four Lorentz curvature envelopes simultaneously.
Only one occupied strand is reserved for the noncompact Haar majorant. -/
noncomputable section
open Finset Real
namespace LQG.Continuum.BoostRadial
open BoostJet HanFace CenterResidue Transfer LQG.SpinFoam
theorem reserve_one {m:ℕ}(N:Occupation (3*m+1))(hs:N∈states (3*m+1))(g:ℝ)(xs:List Frame){c:ℝ}(H:CenterResidue.rate  ≤  c)(B:‖mode g 0 xs‖  ≤  c):
 ‖∏i:Fin (3*m+1),(mode g i xs)^(N i).val‖  ≤  
 (2*major xs)*c^(N 0).val:=by
  have C:1/2  ≤  c:=(by norm_num [CenterResidue.rate,tilt]:1/2  ≤  CenterResidue.rate).trans H
  have cp:0  ≤  c:=by linarith
  have M:0  ≤  major xs:=(major_range _).1.le
  cases eq:(N 0).val with
  | zero=>simpa only [eq,pow_zero,mul_one] using (occupied_cap N hs g xs).trans (by linarith :major xs  ≤  2*major xs)
  | succ d=>
    rw [Fin.prod_univ_succ,norm_mul,norm_pow,norm_prod,eq,pow_succ]
    have P:‖mode g 0 xs‖^d  ≤  c^d:=pow_le_pow_left₀ (norm_nonneg _) B d
    have Q: ∏i:Fin (3*m),‖mode g (Fin.succ i).val xs^(N i.succ).val‖  ≤  1:=by
      apply prod_le_one₀ (fun _ _=>norm_nonneg _);intro i _
      rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) (mode_bound _ _ _)
    calc _  ≤  c^d*major xs:=(mul_le_of_le_one_right (by positivity) Q).trans
          (mul_le_mul P (mode_major g 0 _) (norm_nonneg _) (pow_nonneg cp _))
         _  ≤  _:=by rw [pow_succ];nlinarith [mul_nonneg (mul_nonneg (pow_nonneg cp d) M) (show 0  ≤  2*c-1 by linarith)]
theorem retained_generic {t:ℝ}(ht:t∈band){m:ℕ}(hm:1   ≤   m)(g:ℝ)(xs:List Frame){c:ℝ}(HC:CenterResidue.rate  ≤  c)(B:‖mode g 0 xs‖  ≤  c):
 ‖faceIntegral (3*m+1) (t^3/4) g xs‖   ≤  
 major xs*((2*Angular.momentBound)*c^m):=by
  have C:0  ≤  c:=(by norm_num [CenterResidue.rate,tilt]:0  ≤  CenterResidue.rate).trans HC
  have H:1  ≤  c*tilt:=by
    have e:=mul_le_mul_of_nonneg_right HC (show 0  ≤  tilt by norm_num [tilt])
    simpa [CenterResidue.rate,tilt] using e
  have A:3  ≤  3*m+1:=by omega
  have M:0  ≤  2*major xs:=mul_nonneg (by norm_num) (major_range _).1.le
  apply (mean_abs A (band_switch ht).1 (fun i=>mode g i xs)).trans
  calc _   ≤   HanFace.mean (t^3/4) (3*m+1) (fun n=>(2*major xs*c^m)*tilt^(Angular.loss n)):=by
         apply mean_mono_on A (band_switch ht).1;intro n hn
         apply (reserve_one n hn g xs HC B).trans
         rw [mul_assoc (2*major xs) (c^m)];apply mul_le_mul_of_nonneg_left _ M
         have e:(n 0).val+Angular.loss n=m:=Nat.add_sub_of_le (Angular.half_cap hn)
         calc _  ≤  c^(n 0).val*(c*tilt)^(Angular.loss n):=le_mul_of_one_le_right (pow_nonneg C _) (one_le_pow₀ H)
              _=_:=by rw [mul_pow,←mul_assoc,←pow_add,e]
       _  ≤  _:=by
         rw [mean_scale]
         calc _  ≤  (2*major xs*c^m)*Angular.momentBound:=mul_le_mul_of_nonneg_left (Angular.loss_moment hm ht) (mul_nonneg M (pow_nonneg C _))
              _=_:=by ring
def floorQ:ℝ:=249/250
def qFrame (G:Frame):ℝ:=max (capR (rDist G)) floorQ
def qWord (xs:List Frame):ℝ:=(xs.map qFrame).prod
theorem q_range (G:Frame):0  ≤  qFrame G ∧ qFrame G  ≤  1:=
 ⟨(cap_range _).1.le.trans (le_max_left _ _),max_le (cap_range _).2 (by norm_num [floorQ])⟩
theorem word_floor (xs:List Frame):0  ≤  qWord xs ∧ floorQ^xs.length  ≤  qWord xs:=by
  induction xs with
  | nil=>simp [qWord]
  | cons g gs ih=>
    simp only [qWord,List.map_cons,List.prod_cons,List.length_cons]
    constructor
    · exact mul_nonneg (q_range _).1 ih.1
    · rw [pow_succ'];exact mul_le_mul (le_max_right ..) ih.2 (pow_nonneg (by norm_num [floorQ]) _) (q_range _).1
theorem half_word (g:ℝ)(xs:List Frame):‖mode g 0 xs‖  ≤  qWord xs:=by
  let b (x:List Frame):=(x.map (fun G=>capR (rDist G))).prod
  have aux (x:List Frame):scaledContr (word g 1 x) (b x) ∧ 0 ≤ b x ∧ b x ≤ qWord x:=by
    induction x with
    | nil=>exact ⟨⟨1,(by intro v;simp),by simp [word,b]⟩,by simp [b],by simp [b,qWord]⟩
    | cons f x ih=>exact ⟨product_scaled (actual_half_strict _ _) ih.1,mul_nonneg (cap_range _).1.le ih.2.1,
          mul_le_mul (le_max_left ..) ih.2.2 ih.2.1 (q_range _).1⟩
  exact (mode_scaled (aux xs).2.1 (aux xs).1).trans (aux xs).2.2
theorem all_corners {t:ℝ}(ht:t∈band){m:ℕ}(hm:1  ≤  m)(g:ℝ)(xs:List Frame)(length:xs.length=4):
 ‖faceIntegral (3*m+1) (t^3/4) g xs‖  ≤  major xs*((2*Angular.momentBound)*(qWord xs)^m):=by
  apply retained_generic ht hm g xs _ (half_word g xs)
  have H:=(word_floor xs).2;rw [length] at H
  exact (by norm_num [CenterResidue.rate,tilt,floorQ]:CenterResidue.rate ≤ floorQ^4).trans H
#print axioms all_corners
end LQG.Continuum.BoostRadial
