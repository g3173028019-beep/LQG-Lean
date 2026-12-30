import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! Sharp majorant for independent cutoffs and fugacities of six bulk
faces once two opposite faces have received inverse dimensions at both
vertices. Kept separate from all Lorentzian geometry: this file does
not assume that a mode estimate is sharp or gives the graph divergence. -/
namespace LQG.SpinFoam.BulkCounting
open Finset MeasureTheory
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def degree (S : Finset ι) (i : ι) := if i ∈ S then 1 else 3

def kernel (q : ℝ) (selected : Bool) : ℝ :=
  if selected then 1/(1-q)^2 else (1+4*q+q^2)/(1-q)^4

lemma linear_hasSum {q : ℝ} (hq : ‖q‖<1) :
    HasSum (fun n : ℕ => ((n:ℝ)+1)*q^n) (kernel q true) := by
  have E := (hasSum_pow_mul_geometric_of_norm_lt_one 1 hq).add
    (hasSum_geometric_of_norm_lt_one hq)
  have ne : 1-q ≠ 0 := sub_ne_zero.mpr (fun e => by rw [←e,norm_one] at hq; exact hq.false)
  convert E using 1
  · ext n;ring
  · unfold kernel;norm_num [sum_range_succ,Nat.factorial,Nat.stirlingSecond]
    field_simp [ne];ring

lemma cubic_hasSum {q : ℝ} (hq : ‖q‖<1) :
    HasSum (fun n : ℕ => ((n:ℝ)+1)^3*q^n) (kernel q false) := by
  have E (k : ℕ) := hasSum_pow_mul_geometric_of_norm_lt_one k hq
  have h := (((E 3).add ((E 2).mul_left 3)).add ((E 1).mul_left 3)).add (E 0)
  have ne : 1-q ≠ 0 := sub_ne_zero.mpr (fun e => by rw [←e,norm_one] at hq; exact hq.false)
  convert h using 1
  · ext n;ring
  · unfold kernel;norm_num [sum_range_succ,Nat.factorial,Nat.stirlingSecond]
    field_simp [ne];ring

lemma one_series (S : Finset ι) (i : ι) (q : ℝ) (h : ‖q‖<1) :
    HasSum (fun n:ℕ => ((n:ℝ)+1)^degree S i * q^n) (kernel q (decide (i∈S))) := by
  by_cases hi : i ∈ S
  · simpa [degree,hi] using linear_hasSum h
  · simpa [degree,hi] using cubic_hasSum h

lemma product_series (S : Finset ι) (q : ι → ℝ) (h : ∀i,‖q i‖<1) :
    HasSum (fun n : ι → ℕ => ∏i, ((n i:ℝ)+1)^degree S i * (q i)^n i)
      (∏i,kernel (q i) (decide (i∈S))) := by
  let f := fun i : ι => fun n : ℕ => ((n:ℝ)+1)^degree S i * (q i)^n
  have I(i:ι):Integrable (f i) Measure.count := by
    rw [integrable_count_iff];exact (one_series S i (q i) (h i)).summable.norm
  have eq:Measure.pi (fun _:ι=>(Measure.count:Measure ℕ))=Measure.count:=
    Measure.ext_of_singleton fun _=>by simp
  have J:=Integrable.fintype_prod (μ:=fun _:ι=>(Measure.count:Measure ℕ)) I
  rw [eq] at J
  have jp := integral_countable J
  simp [measureReal_def] at jp
  have V : (∑' n:ι → ℕ, ∏ i, f i (n i)) = ∏i,kernel (q i) (decide (i∈S)) := by
    rw [←jp,←eq,integral_fintype_prod_eq_prod]
    apply prod_congr rfl;intro i _
    have fi:=integral_countable (I i);simp [measureReal_def] at fi
    rw [fi];exact (one_series S i (q i) (h i)).tsum_eq
  exact V ▸ (summable_norm_iff.mp (integrable_count_iff.mp J)).hasSum

lemma cutoff_bound (S : Finset ι) (K : ℕ) :
    (∑ n ∈ Fintype.piFinset (fun _ : ι => range (K+1)), ∏i, ((n i:ℝ)+1)^degree S i)
      ≤ ((K:ℝ)+1)^(Fintype.card ι + ∑i,degree S i) := by
  let box := Fintype.piFinset (fun _ : ι => range (K+1))
  have pt (n : ι → ℕ) (hn : n∈box) :
      (∏i, ((n i:ℝ)+1)^degree S i) ≤ ∏i, ((K:ℝ)+1)^degree S i := by
    apply prod_le_prod₀ (fun _ _ => by positivity)
    intro i _;apply pow_le_pow_left₀ (by positivity)
    have hi := Fintype.mem_piFinset.mp hn i
    exact_mod_cast Nat.succ_le_succ (Nat.lt_succ_iff.mp (mem_range.mp hi))
  calc _ ≤ ∑ _n ∈ box, ∏i, ((K:ℝ)+1)^degree S i := sum_le_sum pt
       _ = _ := by
         simp only [box,sum_const,nsmul_eq_mul,Fintype.card_piFinset,card_range,
           prod_const,card_univ,Nat.cast_pow,Nat.cast_add,Nat.cast_one,pow_add,prod_pow_eq_pow_sum]

#print axioms product_series
#print axioms cutoff_bound
end
end LQG.SpinFoam.BulkCounting
