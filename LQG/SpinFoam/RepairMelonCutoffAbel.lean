import LQG.SpinFoam.RepairMelonGlobalSchatten
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
namespace LQG.SpinFoam.Melon
open Complex Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 180000

lemma finite_dim_sum (K:ℕ) :
    (∑k∈range (K+1),dim k)=((K:ℝ)+1)*((K:ℝ)+2)/2 := by
  induction K with
  | zero => norm_num [dim]
  | succ K ih =>
      rw [show K.succ+1=K+1+1 by omega,sum_range_succ,ih]
      simp only [Nat.cast_succ,dim,Nat.cast_add,Nat.cast_one]
      ring

theorem melon_finite_sum_bound (γ:ℝ)(nC:ℝ)(b:External→ℕ)(A B:Boundary)(ca cb:ℕ)
    (h:∀n:Spins,‖pairTerm γ b A B ca cb n‖≤nC*faceWeight n) (K:ℕ) :
    (∑n∈Fintype.piFinset (fun _:Internal=>range (K+1)),‖pairTerm γ b A B ca cb n‖)≤
      nC*(((K:ℝ)+1)*((K:ℝ)+2)/2)^6 := by
  calc
    _ ≤ ∑n∈Fintype.piFinset (fun _:Internal=>range (K+1)),nC*faceWeight n :=
      sum_le_sum (fun _ _=>h _)
    _ = _ := by
      rw [←mul_sum]
      unfold faceWeight
      rw [sum_prod_piFinset]
      simp only [finite_dim_sum,Finset.prod_const,Finset.card_univ,counts.1]

lemma dim_geometric_hassum (q:ℝ)(h₀:0≤q)(h₁:q<1) :
    HasSum (fun k:ℕ=>dim k*q^k) (1/(1-q)^2) := by
  have h : ‖q‖<1:=by simpa only [Real.norm_of_nonneg h₀] using h₁
  simpa [Nat.choose_one_right,dim] using hasSum_choose_mul_geometric_of_norm_lt_one 1 h

lemma dim_geometric_joint (q:Internal→ℝ)(h₀:∀i,0≤q i)(h₁:∀i,q i<1) :
    HasSum (fun n:Spins=>∏i,dim (n i)*q i^n i) (∏i,1/(1-q i)^2) := by
  let f(i:Internal)(k:ℕ):ℝ:=dim k*q i^k
  have hi(i:Internal):Integrable (f i) Measure.count:=by
    rw [integrable_count_iff]
    simpa only [f,Real.norm_of_nonneg (mul_nonneg (dim_pos _).le (pow_nonneg (h₀ i) _))] using
      (dim_geometric_hassum (q i) (h₀ i) (h₁ i)).summable
  have hI:=Integrable.fintype_prod (f:=f) (μ:=fun _=>(Measure.count:Measure ℕ)) hi
  have hcount:Measure.pi (fun _:Internal=>(Measure.count:Measure ℕ))=Measure.count:=
    Measure.ext_of_singleton (fun _=>by simp)
  rw [hcount] at hI
  have hS:Summable (fun n:Spins=>∏i,f i (n i)):=by
    rw [integrable_count_iff] at hI
    exact hI.of_norm
  have hT:(∑' n:Spins,∏i,f i (n i))=∏i,1/(1-q i)^2 := by
    have eq:=integral_fintype_prod_eq_prod f (μ:=fun _=>(Measure.count:Measure ℕ))
    rw [hcount,integral_countable hI] at eq
    simp_rw [integral_countable (hi _)] at eq
    simp only [Measure.real,Measure.count_singleton,ENNReal.toReal_one,one_smul] at eq
    simpa [f,(fun i=> (dim_geometric_hassum (q i) (h₀ i) (h₁ i)).tsum_eq)] using eq
  change HasSum (fun n:Spins=>∏i,f i (n i)) _
  rw [←hT]
  exact hS.hasSum

theorem original_melon_cutoff_abel_bounds (b:External→ℕ) :
    ∃ C:ℝ,0≤C ∧ ∀ (γ:ℝ)(A B:Boundary)(ca cb:ℕ),
      (∀ K:ℕ,(∑n∈Fintype.piFinset (fun _:Internal=>range (K+1)),‖pairTerm γ b A B ca cb n‖)≤
        C*(((K:ℝ)+1)*((K:ℝ)+2)/2)^6) ∧
      ∀ (q:Internal→ℝ), (∀i,0≤q i) → (∀i,q i<1) →
        Summable (fun n:Spins=>(∏i,q i^n i)*‖pairTerm γ b A B ca cb n‖) ∧
        (∑'n:Spins,(∏i,q i^n i)*‖pairTerm γ b A B ca cb n‖)≤C*(∏i,1/(1-q i)^2) := by
  obtain ⟨C,hC,h⟩:=original_melon_global_bound b
  refine ⟨C,hC,fun γ A B ca cb=>⟨fun K=>melon_finite_sum_bound γ C b A B ca cb
    (h γ A B ca cb) K,?_⟩⟩
  intro q h₀ h₁
  have hs:Summable (fun n:Spins=>C*(∏i,dim (n i)*q i^n i)):=
    (dim_geometric_joint q h₀ h₁).summable.mul_left C
  have hbd (n:Spins):(∏i,q i^n i)*‖pairTerm γ b A B ca cb n‖≤
      C*(∏i,dim (n i)*q i^n i):=by
    calc
      _ ≤ (∏i,q i^n i)*(C*faceWeight n) := mul_le_mul_of_nonneg_left (h γ A B ca cb n)
        (Finset.prod_nonneg fun i _=>pow_nonneg (h₀ i) _)
      _ = _ := by unfold faceWeight; rw [prod_mul_distrib]; ring
  have hn(n:Spins):0≤(∏i,q i^n i)*‖pairTerm γ b A B ca cb n‖:=
    mul_nonneg (Finset.prod_nonneg fun i _=>pow_nonneg (h₀ i) _) (norm_nonneg _)
  have hSum := Summable.of_nonneg_of_le hn hbd hs
  refine ⟨hSum,?_⟩
  apply (hSum.tsum_le_tsum hbd hs).trans_eq
  rw [tsum_mul_left,(dim_geometric_joint q h₀ h₁).tsum_eq]

#print axioms original_melon_cutoff_abel_bounds
#print axioms melon_finite_sum_bound
#print axioms dim_geometric_joint
end
end LQG.SpinFoam.Melon
