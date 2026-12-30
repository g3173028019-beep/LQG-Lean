import LQG.Continuum.ExcitationTilt
/-! Exact normalized occupation product and a uniform exponential moment in
the physical energy. No independence is postulated for the capped ensemble;
this comparison law appears after explicitly summing its spin-half fibres. -/
noncomputable section
open scoped BigOperators
namespace LQG.Continuum.CenterResidue
open HanFace
def grades (D:ℕ) (i:Fin D) := cas (i.val+2)
def fug (t:ℝ) (D:ℕ) (i:Fin D) := rel t (i.val+2)
def micro (t:ℝ) (D:ℕ) (i:Fin D) := (t^3/4)*((i.val:ℝ)+3)^2

theorem physical_relative {t:ℝ} (ht:0<t) (D:ℕ) (i:Fin D) :
    t^(grades D i)*fug t D i=micro t D i := by
  unfold grades fug micro
  rw [rel_physical ht (i.val+2) (by omega)]
  push_cast
  field_simp [ht.ne'];ring

theorem product_positive {D:ℕ} {q:Fin D→ℝ} (hq:∀i,0≤q i ∧ q i<1) :
    0<measureFactor q ∧ measureFactor q≤1 := by
  unfold measureFactor
  constructor
  · exact Finset.prod_pos (fun i _ => sub_pos.mpr (hq i).2)
  · calc _ ≤ ∏ _:Fin D,(1:ℝ) := Finset.prod_le_prod₀ (fun i _=>(sub_pos.mpr (hq i).2).le) (fun i _=>by linarith [(hq i).1])
         _ = _ := by simp

theorem total_comparison_mass (D:ℕ) (q:Fin D→ℝ) (hq:∀i,0≤q i ∧ q i<1) :
    measureFactor q * (∑' n,productWeight q n)=1 := by
  have h (r:Fin 3): expect (fun _:Fin D=>0) q (fun _=>1) r=1 := by
    induction D with
    | zero => exact expect_empty _ _ _ _
    | succ D ih =>
      rw [expect_neutral _ q hq (by decide:residue 0=0)]
      exact ih _ (fun i=>hq i.castSucc)
  simpa [expect] using h 0

theorem partition_product (D:ℕ) (q:Fin D→ℝ) (hq:∀i,0≤q i ∧ q i<1) :
    (∑' n,productWeight q n)=∏ i,(1-q i)⁻¹ := by
  rw [Finset.prod_inv_distrib]
  have h := total_comparison_mass D q hq
  have hpos := (product_positive hq).1
  change _=(measureFactor q)⁻¹
  apply (mul_left_cancel₀ hpos.ne')
  rw [h,mul_inv_cancel₀ hpos.ne']

theorem tilted_weight (D:ℕ) (t:ℝ) (n:Fin D→ℕ) :
    productWeight (fug t D) n * tilt^(totalEnergy (grades D) n) =
      productWeight (fun i=>boostedQ t (i.val+2)) n := by
  unfold productWeight fug totalEnergy grades boostedQ
  rw [←Finset.prod_pow_eq_pow_sum,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl;intro i _
  rw [mul_pow,←pow_mul]

theorem finite_exponential_moment {t:ℝ} (ht:t∈band) (D:ℕ) :
    Summable (fun n:Fin D→ℕ=>productWeight (fug t D) n * tilt^(totalEnergy (grades D) n)) ∧
    (∑' n:Fin D→ℕ, productWeight (fug t D) n * tilt^(totalEnergy (grades D) n)) ≤ Real.exp 8 := by
  let q := fun i:Fin D=>boostedQ t (i.val+2)
  have hq (i:Fin D): 0≤q i ∧ q i<1 := by
    have h:=boosted_majorant ht i.val
    exact ⟨h.1,(h.2.trans (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num)))).trans_lt (by norm_num)⟩
  simp_rw [tilted_weight]
  exact ⟨summable_weight D q hq,(partition_product D q hq).le.trans (exponential_product ht D)⟩
#print axioms total_comparison_mass
#print axioms finite_exponential_moment
end LQG.Continuum.CenterResidue
