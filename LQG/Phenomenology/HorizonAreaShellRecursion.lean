import LQG.Phenomenology.HorizonMicrocanonicalBounds

/-! # Count genuine real-area shells rather than inserting a smooth density
Removing the terminal-area test in the recursion by its exact zero extension
to negative budget permits subtraction of two distinct physical cuts. A
specified marked fusion edge injects its residual interval into the original
one, without requiring entire puncture words as unverified counting data. -/
namespace LQG.Phenomenology.Horizon.AllSpin
open Real Finset
noncomputable section

def stateCount(k:ℕ)(u:ℝ)(hu:0<u)(A:ℝ)(c:ℕ):ℝ:=(micro k u hu A c:ℝ)
private def seed(A:ℝ)(c:ℕ):ℝ:=if 0≤A ∧ c=0 then 1 else 0

theorem empty_budget (k:ℕ){u A:ℝ}(hu:0<u)(h:A<0)(c:ℕ):stateCount k u hu A c=0:=by
  unfold stateCount;rw [micro,ite_eq_right (not_le.mpr h)];rfl

theorem all_budget_step (k:ℕ){u:ℝ}(hu:0<u)(A:ℝ)(c:ℕ):
    stateCount k u hu A c=seed A c+edgeSum k c (fun a d=>stateCount k u hu (A-colorArea u a) d):=by
  by_cases hp:0≤A
  · rw [stateCount,micro_step k hu hp,seed];simp only [hp,true_and];congr 1
    unfold edgeSum;apply sum_congr rfl;intro i hi;apply sum_congr rfl;intro j hj
    dsimp only
    by_cases h:colorArea u (i+1)≤A
    · rw [ite_eq_left h];rfl
    · rw [ite_eq_right h,empty_budget _ hu (sub_neg.mpr (lt_of_not_ge h))]
  · rw [empty_budget _ hu (lt_of_not_ge hp),seed,ite_eq_right (fun H=>hp H.1),zero_add]
    symm;unfold edgeSum;apply sum_eq_zero;intro i hi;apply sum_eq_zero;intro j hj
    exact empty_budget _ hu (by linarith only [lt_of_not_ge hp,cArea_pos hu i]) _

theorem budget_mono(k:ℕ){u:ℝ}(hu:0<u)(c:ℕ){A B:ℝ}(h:A≤B):stateCount k u hu A c≤stateCount k u hu B c:=by
  by_cases hp:0≤A
  · have hb:0≤B:=hp.trans h
    generalize hm:⌊B/u⌋₊=m
    induction m using Nat.strong_induction_on generalizing A B c with
    | ind m ih=>
      rw [stateCount,stateCount,micro_step k hu hp,micro_step k hu hb];apply add_le_add_right
      unfold edgeSum;apply sum_le_sum;intro i hi;apply sum_le_sum;intro j hj
      dsimp only
      by_cases hA:colorArea u (i+1)≤A
      · have hB:=hA.trans h;rw [ite_eq_left hA,ite_eq_left hB]
        exact ih _ ((budget_decreases hu hB).trans_le hm.le) _ (sub_le_sub_right h _) (sub_nonneg.mpr hA) (sub_nonneg.mpr hB) rfl
      · rw [ite_eq_right hA];split_ifs <;> positivity
  · rw [empty_budget _ hu (lt_of_not_ge hp)];exact Nat.cast_nonneg _

def shellCount(k:ℕ)(u:ℝ)(hu:0<u)(A w:ℝ)(c:ℕ):ℝ:=stateCount k u hu A c-stateCount k u hu (A-w) c

theorem shell_nonneg(k:ℕ){u w:ℝ}(hu:0<u)(hw:0≤w)(A:ℝ)(c:ℕ):0≤shellCount k u hu A w c:=sub_nonneg.mpr (budget_mono _ hu _ (by linarith))

theorem insert_edge_shell {k c a j:ℕ}(ha:0<a)(hak:a≤k)(hj:j≤width k a c){A u w:ℝ}(hu:0<u)(hw:0≤w):
    shellCount k u hu (A-colorArea u a) w (output a c j)≤shellCount k u hu A w c:=by
  let f:=fun a d=>shellCount k u hu (A-colorArea u a) w d
  have form:shellCount k u hu A w c=(seed A c-seed (A-w) c)+edgeSum k c f:=by
    unfold shellCount;rw [all_budget_step,all_budget_step]
    have shift (a:ℕ):(A-colorArea u a)-w=(A-w)-colorArea u a := by ring
    unfold edgeSum f shellCount;simp only [shift,sum_sub_distrib];ring
  have hs:0≤seed A c-seed (A-w) c:=by
    unfold seed;split_ifs with H H' H' <;> try norm_num
    exact False.elim (H ⟨by linarith only [H'.1,hw],H'.2⟩)
  rw [form];apply le_add_of_nonneg_of_le hs
  cases a with
  | zero=>omega
  | succ i=>
    have hrow (r:ℕ):0≤∑l∈range (width k (r+1) c+1),f (r+1) (output (r+1) c l):=sum_nonneg (fun _ _=>shell_nonneg k hu hw _ _)
    have h₁:=single_le_sum (s:=range (width k (i+1) c+1)) (f:=fun l=>f (i+1) (output (i+1) c l)) (fun _ _=>shell_nonneg k hu hw _ _) (mem_range.mpr (Nat.lt_succ_of_le hj))
    have h₂:=single_le_sum (s:=range k) (f:=fun r=>∑l∈range (width k (r+1) c+1),f (r+1) (output (r+1) c l)) (fun r _=>hrow r) (mem_range.mpr (by omega : i<k))
    exact h₁.trans h₂

end
end LQG.Phenomenology.Horizon.AllSpin
#print axioms LQG.Phenomenology.Horizon.AllSpin.insert_edge_shell
