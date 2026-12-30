import LQG.Geometry.CoherentGraspSecondCoeff
import LQG.Geometry.CoherentFundamentalBounds
import LQG.Geometry.CoherentGraspBound

namespace LQG.Geometry.CoherentSecondCoeffBound
noncomputable section
open Matrix Finset Complex
open LQG.Kinematics.Graph
open LQG.Geometry.CoherentGraspTransition (T O coeff)
open LQG.Geometry.CoherentGraspPairTerm (pairCoeff)
open LQG.Geometry.CoherentGraspSecondCoeff
open LQG.Geometry.CoherentFundamentalBounds
open LQG.Geometry.CoherentGraspBound
open LQG.Geometry.CoherentSaddleEnvelope LQG.Geometry.CoherentSaddlePhase
open LQG.Geometry.CoherentHaarNorm LQG.Geometry.NondegenerateCoherentTetra
open LQG.Geometry.PauliGrasp (Axis)

theorem triple_diff {a b c a' b' c':ℂ} {M E:ℝ} (hM:0≤ M) (hE:0≤ E)
    (ha:‖a‖≤ M) (hb:‖b‖≤ M) (hc:‖c‖≤ M) (ha':‖a'‖≤ M) (hb':‖b'‖≤ M) (hc':‖c'‖≤ M)
    (da:‖a-a'‖≤ E) (db:‖b-b'‖≤ E) (dc:‖c-c'‖≤ E) : ‖a*b*c-a'*b'*c'‖≤3*M^2*E := by
  have h : a*b*c-a'*b'*c'=(a-a')*b*c+a'*(b-b')*c+a'*b'*(c-c') := by ring
  rw [h]
  have b1 : ‖(a-a')*b*c‖≤ E*M*M := by simp only [norm_mul];exact mul_le_mul (mul_le_mul da hb (norm_nonneg _) hE) hc (norm_nonneg _) (mul_nonneg hE hM)
  have b2 : ‖a'*(b-b')*c‖≤ M*E*M := by simp only [norm_mul];exact mul_le_mul (mul_le_mul ha' db (norm_nonneg _) hM) hc (norm_nonneg _) (mul_nonneg hM hE)
  have b3 : ‖a'*b'*(c-c')‖≤ M*M*E := by simp only [norm_mul];exact mul_le_mul (mul_le_mul ha' hb' (norm_nonneg _) hM) dc (norm_nonneg _) (mul_nonneg hM hM)
  calc
    _ ≤ ‖(a-a')*b*c+a'*(b-b')*c‖+‖a'*b'*(c-c')‖ := norm_add_le _ _
    _ ≤ (E*M*M+M*E*M)+M*M*E := add_le_add ((norm_add_le _ _).trans (add_le_add b1 b2)) b3
    _ = _ := by ring

theorem pairTerm_diff (n:ℕ) (g:SU2) (p q:Fin 6) :
    ‖pairTerm n g p q-baseTerm g p*baseTerm g q‖≤(4*3*48^2*32:ℝ)/(n+2:ℝ) := by
  let a:=pairCoeff n g 0 (word p).1 (word q).1
  let b:=pairCoeff n g 1 (word p).2.1 (word q).2.1
  let c:=pairCoeff n g 2 (word p).2.2 (word q).2.2
  let a':=T g 0 (word p).1*T g 0 (word q).1
  let b':=T g 1 (word p).2.1*T g 1 (word q).2.1
  let c':=T g 2 (word p).2.2*T g 2 (word q).2.2
  have tb (i:Fin 4) (a b:Axis) : ‖T g i a*T g i b‖≤48 := by
    rw [norm_mul];exact (mul_le_mul (T_bound _ _ _) (T_bound _ _ _) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hh : ‖a*b*c-a'*b'*c'‖≤3*(48:ℝ)^2*(32/(n+2:ℝ)) :=
    triple_diff (by norm_num) (by positivity) (pair_norm_bound _ _ _ _ _) (pair_norm_bound _ _ _ _ _) (pair_norm_bound _ _ _ _ _) (tb _ _ _) (tb _ _ _) (tb _ _ _) (pair_diff_bound _ _ _ _ _) (pair_diff_bound _ _ _ _ _) (pair_diff_bound _ _ _ _ _)
  have he : pairTerm n g p q-baseTerm g p*baseTerm g q=(a*b*c-a'*b'*c')*(O g 3)^2 := by unfold pairTerm baseTerm a b c a' b' c';ring
  rw [he,norm_mul,norm_pow]
  have ho : ‖O g 3‖^2≤4 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (O_bound g 3) 2
    norm_num at h
    exact h
  calc
    _ ≤ (3*(48:ℝ)^2*(32/(n+2:ℝ)))*4 := mul_le_mul hh ho (pow_nonneg (norm_nonneg _) 2) (by positivity)
    _ = _ := by ring

def exchangeCap : ℝ := 36*(4*3*48^2*32)

theorem exchangeCap_nonneg : 0≤ exchangeCap := by unfold exchangeCap;norm_num

theorem sign_norm (p:Fin 6) : ‖sign p‖=1 := by unfold sign;split_ifs <;> simp

theorem exchange_bound (n:ℕ) (g:SU2) : ‖coeff2 n g-(coeff g)^2‖≤ exchangeCap/(n+2:ℝ) := by
  have he : coeff2 n g-(coeff g)^2=∑p:Fin 6,∑q:Fin 6,sign p*sign q*(pairTerm n g p q-baseTerm g p*baseTerm g q) := by
    rw [coeff2,coeff_square]
    simp only [mul_sub,Finset.sum_sub_distrib]
  rw [he]
  calc
    _ ≤ ∑p:Fin 6,‖∑q:Fin 6,sign p*sign q*(pairTerm n g p q-baseTerm g p*baseTerm g q)‖ := norm_sum_le _ _
    _ ≤ ∑p:Fin 6,∑q:Fin 6,‖sign p*sign q*(pairTerm n g p q-baseTerm g p*baseTerm g q)‖ := sum_le_sum (fun _ _=>norm_sum_le _ _)
    _ ≤ ∑_p:Fin 6,∑_q:Fin 6,(4*3*48^2*32:ℝ)/(n+2:ℝ) := by
      apply sum_le_sum;intro p _;apply sum_le_sum;intro q _
      rw [norm_mul,norm_mul,sign_norm,sign_norm,one_mul,one_mul]
      exact pairTerm_diff n g p q
    _ = _ := by simp [exchangeCap,nsmul_eq_mul];ring

theorem base_norm_le_one (g:SU2) : ‖base g‖≤1 := by
  have h : ‖base g‖≤ Real.exp (-(10/9)*loss g) := by simpa [base] using kernel_envelope 1 g
  exact h.trans (Real.exp_le_one_iff.mpr (by linarith only [loss_nonneg g]))

theorem second_main_bound (g:SU2) : ‖(coeff g)^2-(2/27:ℂ)^2*(base g)^2‖≤8*radius g := by
  have hbase : ‖(2/27:ℂ)*base g‖≤2/27 := by
    rw [norm_mul,show ‖(2/27:ℂ)‖=(2/27:ℝ) by norm_num [norm_div]]
    simpa using mul_le_mul_of_nonneg_left (base_norm_le_one g) (by norm_num:(0:ℝ)≤2/27)
  have hC : ‖coeff g‖≤3 := by
    have h : coeff g=delta g+(2/27:ℂ)*base g := by unfold delta;ring
    calc
      _ = ‖delta g+(2/27:ℂ)*base g‖ := congrArg norm h
      _ ≤ ‖delta g‖+‖(2/27:ℂ)*base g‖ := norm_add_le _ _
      _ ≤ _ := by linarith only [delta_bound g,radius_le_one g,hbase]
  have hsum : ‖coeff g+(2/27:ℂ)*base g‖≤4 := (norm_add_le _ _).trans (by linarith only [hC,hbase])
  have h : (coeff g)^2-(2/27:ℂ)^2*(base g)^2=delta g*(coeff g+(2/27:ℂ)*base g) := by unfold delta;ring
  rw [h,norm_mul]
  calc
    _ ≤ (2*radius g)*4 := mul_le_mul (delta_bound g) hsum (norm_nonneg _) (by positivity [radius_nonneg g])
    _ = _ := by ring

def delta2 (n:ℕ) (g:SU2) : ℂ := coeff2 n g-(2/27:ℂ)^2*(base g)^2

theorem total_bound (n:ℕ) (g:SU2) : ‖delta2 n g‖≤ exchangeCap/(n+2:ℝ)+8*radius g := by
  have h : delta2 n g=(coeff2 n g-(coeff g)^2)+((coeff g)^2-(2/27:ℂ)^2*(base g)^2) := by unfold delta2;ring
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (exchange_bound n g) (second_main_bound g))

#print axioms exchange_bound
#print axioms second_main_bound
#print axioms total_bound
end
end LQG.Geometry.CoherentSecondCoeffBound
