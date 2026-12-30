import LQG.Continuum.SingleTail
/-! Sum the microscopic high-spin probability bound without a cutoff-dependent
number of species in the constant. Uniform control of the *total excess
Casimir*, not just any particular spin. -/
noncomputable section
open scoped BigOperators
open LQG.Continuum.HanFace
namespace LQG.Continuum.Transfer

private theorem layers (A m:ℕ) (hm:m≤A) (v:ℝ) :
    (∑ j ∈ Finset.range A, if j+1≤m then v else 0)=(m:ℝ)*v := by
  rw [← Finset.sum_filter]
  have he : (Finset.range A).filter (fun j => j+1≤m) = Finset.range m := by
    ext j; simp only [Finset.mem_filter,Finset.mem_range]; omega
  rw [he]
  simp

theorem layer_cake {A:ℕ} (l:ℝ) (i:Fin A) :
    (∑ j ∈ Finset.range A, tail l i (j+1))=mean l A (fun n => (n i).val) := by
  simp only [mean,moment,tail,←Finset.sum_div]
  congr 1
  simp_rw [tail_event, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  exact layers A (n i).val (by have := (n i).isLt; omega) (weight l n)

def highBudget {A:ℕ} (n:Occupation A) : ℝ :=
  ∑ i : Fin A, if 1 ≤ i.val then (cas (i.val+1):ℝ)*((n i).val:ℝ) else 0

theorem budget_layers {A:ℕ} (l:ℝ) :
    mean l A highBudget =
      ∑ i : Fin A, ∑ j ∈ Finset.range A, if 1 ≤ i.val then
        (cas (i.val+1):ℝ)*tail l i (j+1) else 0 := by
  unfold mean moment highBudget
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : 1 ≤ i.val
  · simp only [if_pos hi, mul_assoc]
    rw [← Finset.mul_sum,← Finset.mul_sum,layer_cake,mul_div_assoc]
    rfl
  · simp [hi]

private theorem mode_domination (δ:ℝ) (hδ:0<δ) (i j:ℕ) :
    (cas (i+1):ℝ)*Real.exp (-δ*(cas (i+1):ℝ)*((j:ℝ)+1)) ≤
      (2/δ)*(Real.exp (-δ/2))^i*(Real.exp (-δ/2))^j := by
  let E := (cas (i+1):ℝ)
  have hE : max (i:ℝ) 1 ≤ E := by
    dsimp [E,cas]; push_cast; apply max_le <;> nlinarith
  have he : 1≤E := (le_max_right ..).trans hE
  have hei : (i:ℝ)≤E := (le_max_left ..).trans hE
  have hm : (i:ℝ)+(j:ℝ)≤E*((j:ℝ)+1) := by nlinarith [mul_nonneg (sub_nonneg.mpr he) (Nat.cast_nonneg j : 0≤(j:ℝ))]
  have hL := Real.add_one_le_exp (δ*E*((j:ℝ)+1)/2)
  have hd : E ≤ (2/δ)*Real.exp (δ*E*((j:ℝ)+1)/2) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
    nlinarith [mul_nonneg (mul_nonneg hδ.le (by linarith : 0≤E)) (Nat.cast_nonneg j : 0≤(j:ℝ))]
  change E*Real.exp (-δ*E*((j:ℝ)+1)) ≤ _
  calc _ ≤ ((2/δ)*Real.exp (δ*E*((j:ℝ)+1)/2))*Real.exp (-δ*E*((j:ℝ)+1)) :=
          mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le
       _ = (2/δ)*Real.exp ((-δ/2)*(E*((j:ℝ)+1))) := by
          rw [mul_assoc,←Real.exp_add]; congr 2; ring
       _ ≤ (2/δ)*Real.exp ((-δ/2)*((i:ℝ)+(j:ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hm (by linarith))
       _ = _ := by rw [mul_add,Real.exp_add,mul_comm (-δ/2) (i:ℝ),
          mul_comm (-δ/2) (j:ℝ),Real.exp_natCast_mul,Real.exp_natCast_mul,mul_assoc]

private theorem geom_bound {a:ℝ} (h0:0≤a) (h1:a<1) (A:ℕ) :
    (∑ j ∈ Finset.range A, a^j) ≤ (1-a)⁻¹ := by
  have hh := hasSum_geometric_of_lt_one h0 h1
  exact (hh.summable.sum_le_tsum _ (fun j _ => pow_nonneg h0 j)).trans_eq hh.tsum_eq

/-- Explicit finite constant valid for the full unbounded spin tower. -/
def excitationBound (l:ℝ) : ℝ :=
  (4*l)*(2/Fugacity.gap l)*(1-Real.exp (-Fugacity.gap l/2))⁻¹*(1-Real.exp (-Fugacity.gap l/2))⁻¹

theorem expected_high_budget {A:ℕ} (hA:3≤A) {l:ℝ} (hl:0<l) (hs:(9:ℝ)^3<(4:ℝ)^8*l^5) :
    mean l A highBudget ≤ excitationBound l := by
  let δ := Fugacity.gap l
  let a := Real.exp (-δ/2)
  let C := (4*l)*(2/δ)
  have hδ : 0<δ := (Fugacity.positive_uniform_gap hl hs).1
  have ha : 0<a := Real.exp_pos _
  have ha' : a<1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hC : 0≤C := by dsimp [C];positivity
  rw [budget_layers]
  calc _ ≤ ∑ i : Fin A, ∑ j ∈ Finset.range A, C*a^i.val*a^j := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro j _
          by_cases hi : 1 ≤ i.val
          · rw [if_pos hi]
            have h := all_spin_tail hA hl hs i hi (j+1) (by omega)
            have h1 := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (cas (i.val+1)) : 0≤(cas (i.val+1):ℝ))
            have h2 := mul_le_mul_of_nonneg_left (mode_domination δ hδ i.val j) (show 0≤4*l by positivity)
            push_cast at h1
            dsimp only [a,C]
            linarith only [show (cas (i.val+1):ℝ)*tail l i (j+1) ≤ 4*l*((cas (i.val+1):ℝ)*Real.exp (-δ*(cas (i.val+1):ℝ)*((j:ℝ)+1))) by simpa only [mul_left_comm,mul_assoc,δ] using h1,show 4*l*((cas (i.val+1):ℝ)*Real.exp (-δ*(cas (i.val+1):ℝ)*((j:ℝ)+1)))≤4*l*(2/δ)*Real.exp (-δ/2)^i.val*Real.exp (-δ/2)^j by simpa only [mul_assoc] using h2]
          · rw [if_neg hi]; positivity
       _ = C*(∑ i ∈ Finset.range A, a^i)*(∑ j ∈ Finset.range A, a^j) := by
          simp_rw [←Finset.mul_sum,←Finset.sum_mul]
          rw [←Finset.mul_sum,Fin.sum_univ_eq_sum_range]
       _ ≤ C*(1-a)⁻¹*(1-a)⁻¹ := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left (geom_bound ha.le ha' A) hC)
            (geom_bound ha.le ha' A) (Finset.sum_nonneg (fun j _ => pow_nonneg ha.le j))
            (mul_nonneg hC (inv_nonneg.mpr (sub_nonneg.mpr ha'.le)))
       _ = _ := rfl

#print axioms layer_cake
#print axioms expected_high_budget
end LQG.Continuum.Transfer
