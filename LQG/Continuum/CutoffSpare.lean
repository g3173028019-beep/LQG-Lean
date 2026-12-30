import LQG.Continuum.ExcitationBudget
/-! The ensemble is capped, not microcanonical. A separate injection is needed
to control unspent Casimir. Omitting this step would not prove condensation. -/
noncomputable section
open scoped BigOperators
open LQG.Continuum.HanFace
namespace LQG.Continuum.Transfer

def spareThirds {A:ℕ} (n:Occupation A) := (A-energy n)/3
def vacancy (l:ℝ) (A r:ℕ) : ℝ :=
  (∑ n ∈ (states A).filter (fun n => r≤spareThirds n), weight l n) / (face l A).eval 1

theorem vacancy_tail {A:ℕ} (hA:3≤A) {l:ℝ} (hl:0<l) (r:ℕ) (hr:0<r) :
    vacancy l A r ≤ ((4*l)⁻¹)^r := by
  let z : Fin A := ⟨0,by omega⟩
  let ev := (states A).filter (fun n => r≤spareThirds n)
  have h : (∑ n ∈ ev,weight l n) ≤ ∑ m ∈ boxes A (A-3*r), wt l m := by
    apply Finset.sum_le_sum_of_injOn natView
    · intro x _ y _ hxy; funext i; apply Fin.ext; exact congrFun hxy i
    · intro m hm
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hm
      apply mem_boxes.mpr
      change energy n ≤ A-3*r
      have h := (Finset.mem_filter.mp hn).2
      change r ≤ (A-energy n)/3 at h
      omega
    · intro _ _; exact le_rfl
    · intro m _ _; exact (wt_pos hl m).le
  by_cases hc : 3*r ≤ A
  · have hcost : cost (block z r)=3*r := by simp [block_cost,z,cas,mul_comm]
    have he := actual_event l (block z r) (by rw [hcost]; omega)
    rw [event_translate _ _ _ (hcost ▸ hc),hcost,block_weight] at he
    norm_num [z] at he
    have htail := (div_le_one (positive_partition hl hA)).mp (tail_le_one hA hl z r)
    have hweight : (4*l)^r*(∑ n ∈ ev, weight l n) ≤ (face l A).eval 1 := by
      calc _ ≤ (4*l)^r*(∑ n ∈ boxes A (A-3*r), wt l n) := mul_le_mul_of_nonneg_left h (by positivity)
           _ = event l (block z r) := by simpa [z,mul_comm l 4] using he.symm
           _ ≤ _ := htail
    change (∑ n ∈ ev, weight l n) / (face l A).eval 1 ≤ _
    rw [inv_pow,←one_div,div_le_div_iff₀ (positive_partition hl hA) (by positivity),one_mul,mul_comm]
    exact hweight
  · have hzero : (∑ n ∈ ev, weight l n)=0 := by
      apply Finset.sum_eq_zero
      intro n hn
      have hh := (Finset.mem_filter.mp hn).2
      change r ≤ (A-energy n)/3 at hh
      omega
    change (∑ n ∈ ev, weight l n) / _ ≤ _
    rw [hzero,zero_div]; positivity

theorem vacancy_layers {A:ℕ} (l:ℝ) :
    mean l A (fun n => (spareThirds n:ℝ)) = ∑ q ∈ Finset.range A, vacancy l A (q+1) := by
  simp only [mean,moment,vacancy,←Finset.sum_div]
  congr 1
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  have ha : spareThirds n≤A := by unfold spareThirds;omega
  rw [← Finset.sum_filter]
  have he : (Finset.range A).filter (fun j => j+1≤spareThirds n) = Finset.range (spareThirds n) := by
    ext j; simp only [Finset.mem_filter,Finset.mem_range]; omega
  rw [he];simp

def spareBound (l:ℝ) := 3*(1-(4*l)⁻¹)⁻¹+2

theorem mean_mono_on {A:ℕ} (hA:3≤A) {l:ℝ} (hl:0<l) {f g:Occupation A→ℝ}
    (h:∀ n ∈ states A,f n≤g n) : mean l A f≤mean l A g := by
  unfold mean moment
  apply div_le_div_of_nonneg_right _ (positive_partition hl hA).le
  exact Finset.sum_le_sum (fun n hn => mul_le_mul_of_nonneg_right (h n hn) (positive_weight hl n).le)

theorem mean_const {A:ℕ} (hA:3≤A) {l:ℝ} (hl:0<l) (c:ℝ) :
    mean l A (fun _ => c)=c := by
  simp only [mean,moment,←Finset.mul_sum,←cutoff_partition]
  field_simp [(positive_partition hl hA).ne']

theorem mean_add {A:ℕ} (l:ℝ) (f g:Occupation A→ℝ) :
    mean l A (fun n => f n+g n)=mean l A f+mean l A g := by
  simp only [mean,moment,add_mul,Finset.sum_add_distrib,add_div]
theorem mean_scale {A:ℕ} (l c:ℝ) (f:Occupation A→ℝ) :
    mean l A (fun n => c*f n)=c*mean l A f := by
  simp only [mean,moment,mul_assoc,←Finset.mul_sum,mul_div_assoc]

theorem expected_spare {A:ℕ} (hA:3≤A) {l:ℝ} (hl:0<l) (hz:1<4*l) :
    mean l A (fun n => ((A-energy n:ℕ):ℝ)) ≤ spareBound l := by
  let a := (4*l)⁻¹
  have ha : 0≤a := by dsimp [a];positivity
  have ha' : a<1 := (inv_lt_one₀ (by positivity : 0<4*l)).mpr hz
  have hg := hasSum_geometric_of_lt_one ha ha'
  have hv : mean l A (fun n => (spareThirds n:ℝ)) ≤ (1-a)⁻¹ := by
    rw [vacancy_layers]
    calc _ ≤ ∑ j ∈ Finset.range A,a^j := by
            apply Finset.sum_le_sum
            intro j _
            have h := vacancy_tail hA hl (j+1) (by omega)
            exact h.trans (by change a^(j+1)≤a^j;rw [pow_succ];exact mul_le_of_le_one_right (pow_nonneg ha _) ha'.le)
         _ ≤ _ := (hg.summable.sum_le_tsum _ (fun j _ => pow_nonneg ha j)).trans_eq hg.tsum_eq
  calc _ ≤ mean l A (fun n => 3*(spareThirds n:ℝ)+2) := by
          apply mean_mono_on hA hl;intro n _
          have h : A-energy n≤3*spareThirds n+2 := by unfold spareThirds;omega
          exact_mod_cast h
       _ = 3*mean l A (fun n => (spareThirds n:ℝ))+2 := by
          rw [mean_add,mean_scale,mean_const hA hl]
       _ ≤ _ := by change _≤3*(1-a)⁻¹+2;linarith
#print axioms vacancy_tail
#print axioms expected_spare
end LQG.Continuum.Transfer
