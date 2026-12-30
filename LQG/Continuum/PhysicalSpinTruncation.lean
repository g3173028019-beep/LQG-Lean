import LQG.Continuum.CenterFibreFormula
import LQG.Continuum.Condensation
/-! Uniform removal of all very-high-spin levels from the *original finite
centred face*. The error does not increase with the geometric cutoff m.
This legitimate order-of-limits estimate is separate from the fibre limit. -/
noncomputable section
open scoped BigOperators
namespace LQG.Continuum.CenterResidue
open HanFace Transfer

def keep {A:ℕ} (K:ℕ) (n:Occupation A) := ∀ i:Fin A, K ≤ i.val → (n i).val=0
instance {A} (K) (n:Occupation A) : Decidable (keep K n) := by unfold keep;infer_instance

def badMass (l:ℝ) (A K:ℕ) :=
  (∑ n ∈ (states A).filter (fun n => ¬keep K n),weight l n)/(face l A).eval 1

theorem bad_implies_cost {A K:ℕ} (hK:1≤K) (n:Occupation A) (hb:¬keep K n) :
    (cas (K+1):ℝ) ≤ highBudget n := by
  unfold keep at hb
  push Not at hb
  obtain ⟨i,hik,hni⟩ := hb
  have hi : 1 ≤ i.val := hK.trans hik
  have hcc : cas (K+1)≤cas (i.val+1) := by
    unfold cas;exact Nat.mul_le_mul (by omega) (by omega)
  have hn : (1:ℝ)≤(n i).val := by exact_mod_cast (show 1≤(n i).val by omega)
  have h := Finset.single_le_sum (s:=Finset.univ) (a:=i)
    (f:=fun k:Fin A => if 1 ≤ k.val then (cas (k.val+1):ℝ)*((n k).val:ℝ) else 0)
    (fun j _ => by split_ifs <;> positivity) (Finset.mem_univ i)
  rw [if_pos hi] at h
  exact (show (cas (K+1):ℝ)≤(cas (i.val+1):ℝ) by exact_mod_cast hcc).trans
    ((le_mul_of_one_le_right (Nat.cast_nonneg _) hn).trans h)

theorem bad_probability {A K:ℕ} (hA:3≤A) (hK:1≤K) {l:ℝ} (hl:0<l)
    (hs:(9:ℝ)^3<(4:ℝ)^8*l^5) : badMass l A K ≤ excitationBound l/(cas (K+1):ℝ) := by
  have hE : 0<(cas (K+1):ℝ) := by unfold cas;positivity
  apply (le_div_iff₀ hE).2
  apply le_trans _ (expected_high_budget hA hl hs)
  unfold badMass mean moment
  rw [div_mul_eq_mul_div,Finset.sum_mul]
  apply div_le_div_of_nonneg_right _ (positive_partition hl hA).le
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro n _
  by_cases hb : keep K n
  · simp only [hb,not_true_eq_false,if_false]
    apply mul_nonneg _ (positive_weight hl n).le
    exact Finset.sum_nonneg (fun i _ => by split_ifs <;> positivity)
  · simp only [hb,not_false_eq_true,if_true]
    simpa [mul_comm] using mul_le_mul_of_nonneg_right (bad_implies_cost hK n hb) (positive_weight hl n).le

private theorem ratio_restrict {Q R S T:ℝ} (hQ:0≤Q) (hR:0≤R) (hP:0<Q+R)
    (hS:|S|≤Q) (hT:|T|≤R) : |(S+T)/(Q+R)-S/Q|≤2*(R/(Q+R)) := by
  by_cases hz : Q=0
  · subst Q
    have he : S=0 := abs_nonpos_iff.mp hS
    simp [he] at hP ⊢
    rw [abs_div,abs_of_pos hP]
    rw [div_self hP.ne',mul_one]
    apply (div_le_iff₀ hP).2;linarith
  · have hq : 0<Q := lt_of_le_of_ne hQ (Ne.symm hz)
    have he : (S+T)/(Q+R)-S/Q=(Q*T-S*R)/((Q+R)*Q) := by
      field_simp [hz,hP.ne'];ring
    rw [he,abs_div,abs_of_pos (mul_pos hP hq),div_le_iff₀ (mul_pos hP hq)]
    have h := abs_sub (Q*T) (S*R)
    rw [abs_mul,abs_mul,abs_of_nonneg hQ,abs_of_nonneg hR] at h
    have h1 := mul_le_mul_of_nonneg_left hT hQ
    have h2 := mul_le_mul_of_nonneg_right hS hR
    calc _ ≤ 2*(Q*R) := by linarith
         _ = _ := by field_simp [hP.ne']

def partialRatio (b:Bool) (l:ℝ) (A K:ℕ) :=
  let s := (states A).filter (keep K)
  (∑ n ∈ s,(sgn b)^(energy n)*weight l n)/(∑ n ∈ s,weight l n)

theorem uniform_spin_truncation (b:Bool) {A K:ℕ} (hA:3≤A) (hK:1≤K)
    {l:ℝ} (hl:0<l) (hs:(9:ℝ)^3<(4:ℝ)^8*l^5) :
    |signedFace l A b/(face l A).eval 1-partialRatio b l A K| ≤
    2*(excitationBound l/(cas (K+1):ℝ)) := by
  let yes := (states A).filter (keep K)
  let no := (states A).filter (fun n => ¬keep K n)
  let sign := fun n:Occupation A => sgn b^(energy n)*weight l n
  have weight_nonneg (s:Finset (Occupation A)) : 0≤∑ n∈s,weight l n :=
    Finset.sum_nonneg (fun n _ => (positive_weight hl n).le)
  have bound (s:Finset (Occupation A)) : |∑ n∈s,sign n|≤∑ n∈s,weight l n := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum;intro n _
    simp [sign,abs_mul,abs_pow,show |sgn b|=1 by cases b <;> simp [sgn],abs_of_pos (positive_weight hl n)]
  have splitZ : (∑ n∈yes,weight l n)+(∑ n∈no,weight l n)=(face l A).eval 1 := by
    rw [cutoff_partition];exact Finset.sum_filter_add_sum_filter_not _ _ _
  have splitS : (∑ n∈yes,sign n)+(∑ n∈no,sign n)=signedFace l A b := by
    rw [signed_stacks];exact Finset.sum_filter_add_sum_filter_not _ _ _
  have h := ratio_restrict (weight_nonneg yes) (weight_nonneg no) (splitZ ▸ positive_partition hl hA)
    (bound yes) (bound no)
  rw [splitS,splitZ] at h
  exact h.trans (mul_le_mul_of_nonneg_left (bad_probability hA hK hl hs) (by norm_num))
#print axioms bad_probability
#print axioms uniform_spin_truncation
end LQG.Continuum.CenterResidue
