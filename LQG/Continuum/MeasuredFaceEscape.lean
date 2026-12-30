import LQG.Continuum.MeasuredHanFace
/-! Capped occupation condensation for an actual CP¹-reconstructed plaquette
with one positive relative rapidity and arbitrary remaining group corners. -/
noncomputable section
open Finset Matrix Complex Real Set
open scoped BigOperators
namespace LQG.Continuum.BoostRadial
open BoostJet HanFace CenterResidue Transfer LQG.SpinFoam LQG.SpinFoam.Magnetic
open LQG.SpinFoam.LightlikePort LQG.Kinematics.Graph.Spin
def rDist (G:Frame):ℝ:=arcosh (coshDist G)
theorem actual_half_strict (g:ℝ)(G:Frame):scaledContr (operator g 1 G) (capR (rDist G)):=by
  let R:=Real.arcosh (coshDist G)
  obtain ⟨u,v,K⟩:=exists_positive_cartan G
  have K':G=LQG.SpinFoam.Edge.embed u*cartanFrame (2*(R/2))*LQG.SpinFoam.Edge.embed v:=by
    simpa only [show 2*(R/2)=R by ring] using K
  rw [actual_dress g 1 G u v (R/2) K',dress]
  apply scaled_right _ (unitary_contract _ (Dstar _ _))
  apply scaled_left (unitary_contract _ ?_)
  · apply scaled_diag _ (cap_range _).1;intro k
    change ‖transfer g R 1 k.val‖ ≤ capR R
    rw [actual (by decide)];exact spin_half_uniform (Nat.lt_succ_iff.mp k.isLt) _ _
  · rw [Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp (Lightlike.SU2.spinRep 1 v).property
def mode (g:ℝ)(i:ℕ)(xs:List Frame):ℂ:=(word g (i+1) xs).trace/(((i+1:ℕ):ℂ)+1)
theorem mode_scaled {n:ℕ}{A:Matrix (MagIx n) (MagIx n) ℂ}{c:ℝ}(hc:0≤c)(h:scaledContr A c):
 ‖A.trace/((n:ℂ)+1)‖≤c:=by
  obtain ⟨T,t,rfl⟩:=h
  rw [trace_smul,smul_eq_mul,mul_div_assoc,norm_mul,Complex.norm_real,Real.norm_of_nonneg hc]
  exact (mul_le_mul_of_nonneg_left (normalized_trace_le T t) hc).trans_eq (mul_one _)
theorem mode_bound (g:ℝ)(i:ℕ)(xs:List Frame):‖mode g i xs‖≤1:=
  (mode_scaled (major_range xs).1.le (word_scaled g (Nat.succ_pos i) xs)).trans (major_range xs).2
theorem first_mode (g:ℝ)(a:Frame)(xs:List Frame):‖mode g 0 (a::xs)‖ ≤ capR (rDist a):=by
  have C:=(cap_range (rDist a)).1.le
  have b:=product_scaled (actual_half_strict g a) (word_scaled g (by decide:0<1) xs)
  exact (mode_scaled (mul_nonneg C (major_range xs).1.le) b).trans (mul_le_of_le_one_right C (major_range xs).2)
theorem packet_abs {m:ℕ}(N:Occupation (3*m+1))(g:ℝ)(a:Frame)(xs:List Frame):
 ‖∏i:Fin (3*m+1),(mode g i (a::xs))^(N i).val‖≤ (capR (rDist a))^(N 0).val:=by
  rw [Fin.prod_univ_succ,norm_mul,norm_pow,norm_prod]
  apply (mul_le_of_le_one_right (by positivity) ?_).trans (pow_le_pow_left₀ (norm_nonneg _) (first_mode g a xs) _)
  apply prod_le_one₀ (fun _ _=>norm_nonneg _);intro i _
  rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) (mode_bound _ _ _)
theorem mean_abs {A:ℕ}(hA:3≤A){l:ℝ}(hl:0<l)(z:Fin A→ℂ):
 ‖observe A l z‖ ≤ HanFace.mean l A (fun N=>‖∏i:Fin A,(z i)^(N i).val‖):=by
  unfold observe HanFace.mean HanFace.moment;rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (positive_partition hl hA)]
  apply div_le_div_of_nonneg_right _ (positive_partition hl hA).le
  apply (norm_sum_le _ _).trans_eq;apply sum_congr rfl;intro N _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (positive_weight hl N),mul_comm]
theorem actual_face_decay {t:ℝ}(ht:t ∈ band){m:ℕ}(hm:1 ≤ m)(g:ℝ)(a:Frame)(xs:List Frame):
 ‖faceIntegral (3*m+1) (t^3/4) g (a::xs)‖ ≤ Angular.momentBound*(dampingWord (rDist a))^m:=by
  let c:=dampingWord (rDist a)
  have hpos:0≤c:=(cap_range _).1.le.trans (le_max_left ..)
  have H:1≤c*tilt:=by
    have e:=mul_le_mul_of_nonneg_right (le_max_right (capR (rDist a)) CenterResidue.rate) (show 0≤tilt by norm_num [tilt])
    simpa [c,dampingWord,CenterResidue.rate,tilt] using e
  have hA:3 ≤ 3*m+1:=by omega
  apply (mean_abs hA (band_switch ht).1 (fun i=>mode g i (a::xs))).trans
  calc _ ≤ HanFace.mean (t^3/4) (3*m+1) (fun n=>c^m*tilt^(Angular.loss n)):=by
         apply mean_mono_on hA (band_switch ht).1;intro n hn
         apply (packet_abs n g a xs).trans
         apply (pow_le_pow_left₀ (cap_range _).1.le (le_max_left _ _) _).trans
         have e:(n 0).val+Angular.loss n=m:=Nat.add_sub_of_le (Angular.half_cap hn)
         calc _≤c^(n 0).val*(c*tilt)^(Angular.loss n):=le_mul_of_one_le_right (pow_nonneg hpos _) (one_le_pow₀ H)
              _=_:=by rw [mul_pow,←mul_assoc,←pow_add,e]
       _≤_:=by rw [mean_scale,mul_comm Angular.momentBound];exact mul_le_mul_of_nonneg_left (Angular.loss_moment hm ht) (pow_nonneg hpos _)
#print axioms actual_face_decay
end LQG.Continuum.BoostRadial
