import LQG.Continuum.BalancedFugacity
import LQG.Continuum.Center
import LQG.Continuum.Transfer
/-! Exact removal of the spin-half tower in the *actual finite plaquette*.
The arbitrary higher-spin occupations retain their microscopic weights; the
center value follows from the parity of the entire Casimir, including the
omitted vacuum correction. -/
noncomputable section
open Polynomial
open scoped BigOperators
namespace LQG.Continuum.CenterResidue
open HanFace Transfer

def sgn (b:Bool) : ℝ := if b then -1 else 1
def signedFace (l:ℝ) (A:ℕ) (b:Bool) := (face l A).eval (sgn b)

theorem signed_stacks (l:ℝ) (A:ℕ) (b:Bool) : signedFace l A b =
    ∑ n ∈ states A,(sgn b)^(energy n)*weight l n := by
  cases b
  · simp [signedFace,sgn,cutoff_partition]
  · simp [signedFace,sgn,face,eval_finsetSum,stack_center]

private theorem zero_energy {A:ℕ} (n:Occupation A) : energy n=0 ↔ n=0 := by
  constructor
  · intro h; funext i; apply Fin.ext
    have he := component_le_cost (natView n) i
    change (n i).val≤energy n at he
    simp [h] at he
    simpa using he
  · rintro rfl;simp [energy]

/-- Adding exactly the missing vacuum makes each full occupation vector occur once. -/
theorem vacuum_restored (l:ℝ) (A:ℕ) (b:Bool) : signedFace l A b+1 =
    ∑ n:Occupation A, if energy n≤A then (sgn b)^(energy n)*weight l n else 0 := by
  classical
  rw [signed_stacks,← Finset.sum_filter]
  let F := fun n:Occupation A => (sgn b)^(energy n)*weight l n
  have hs : (Finset.univ.filter fun n:Occupation A => energy n≤A) = insert 0 (states A) := by
    ext n; simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,states]
    constructor
    · intro hn
      by_cases he : energy n=0
      · exact Or.inl ((zero_energy n).1 he)
      · exact Or.inr ⟨by omega,hn⟩
    · rintro (rfl|hh)
      · simp [energy]
      · exact hh.2
  have h0 : (0:Occupation A)∉states A := by
    intro hn;have h := (Finset.mem_filter.mp hn).2.1
    rw [(zero_energy (0:Occupation A)).2 rfl] at h;omega
  rw [hs,Finset.sum_insert h0]
  simp [energy,weight,add_comm]

abbrev Higher (D:ℕ) := Fin D → Fin (D+2)
def highE {D:ℕ} (h:Higher D) := ∑ i:Fin D,(h i).val *cas (i.val+2)
def highW {D:ℕ} (l:ℝ) (h:Higher D) := ∏ i:Fin D,(l*((i.val:ℝ)+3)^2)^(h i).val

theorem uncons_energy {D:ℕ} (a:Fin (D+2)) (h:Higher D) :
    energy (Fin.cons a h : Occupation (D+1)) = 3*a.val+highE h := by
  unfold energy highE;rw [Fin.sum_univ_succ];simp [cas,Nat.mul_comm]

theorem uncons_weight {D:ℕ} (l:ℝ) (a:Fin (D+2)) (h:Higher D) :
    weight l (Fin.cons a h : Occupation (D+1))=(4*l)^a.val*highW l h := by
  unfold weight highW;rw [Fin.prod_univ_succ]
  simp [Fin.val_succ,mul_comm l 4,add_assoc]
  congr 1
  · norm_num;rw [mul_comm l]
  · apply Finset.prod_congr rfl
    intro i _;congr 2;ring

private theorem signed_factor (b:Bool) (l:ℝ) (a H:ℕ) (w:ℝ) :
    sgn b^(3*a+H)*((4*l)^a*w)=(sgn b^H*w)*((sgn b)*(4*l))^a := by
  have h : (sgn b)^3 = sgn b := by cases b <;> norm_num [sgn]
  rw [pow_add,pow_mul,h,mul_pow];ring

theorem low_geometric (x:ℝ) (m H:ℕ) (hH:H≤3*m+1) :
    (∑ a:Fin (3*m+2), if 3*a.val+H≤3*m+1 then x^a.val else 0)=
      ∑ a∈Finset.range ((3*m+1-H)/3+1), x^a := by
  rw [Fin.sum_univ_eq_sum_range (fun a:ℕ => if 3*a+H≤3*m+1 then x^a else 0) (3*m+2),←Finset.sum_filter]
  congr 1;ext a
  simp only [Finset.mem_filter,Finset.mem_range];omega

/-- Exact finite analogue of (32), before neglecting any geometric remainder.
Sums over all higher spin configurations; geometric truncation is physical. -/
theorem finite_center_fibres (b:Bool) (l:ℝ) (m:ℕ) :
    signedFace l (3*m+1) b+1 =
    ∑ h:Higher (3*m), if highE h≤3*m+1 then
      ((sgn b)^(highE h)*highW l h)*
        (∑ a∈Finset.range ((3*m+1-highE h)/3+1), (sgn b*(4*l))^a) else 0 := by
  classical
  rw [vacuum_restored]
  let e := Fin.consEquiv (fun _ : Fin (3*m+1) => Fin (3*m+2))
  rw [←e.sum_comp, Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  change (∑ a:Fin (3*m+2), if energy (Fin.cons a h)≤3*m+1 then
      (sgn b)^energy (Fin.cons a h)*weight l (Fin.cons a h) else 0) = _
  simp_rw [uncons_energy,uncons_weight,signed_factor]
  by_cases hH : highE h≤3*m+1
  · rw [if_pos hH,←low_geometric _ _ _ hH,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _;split_ifs <;> simp_all
  · rw [if_neg hH]
    exact Finset.sum_eq_zero (fun a _ => if_neg (by omega))

#print axioms vacuum_restored
#print axioms finite_center_fibres
end LQG.Continuum.CenterResidue
