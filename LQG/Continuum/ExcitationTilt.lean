import LQG.Continuum.PhysicalResiduePacket
/-! A common exponential moment for every actual excited Casimir mode in the
certified fugacity window. This controls configurations too energetic to occur
at the original cap and is stronger than a fixed-rank dominated convergence. -/
noncomputable section
open Real
open scoped BigOperators
namespace LQG.Continuum.CenterResidue
open HanFace

def tilt : ℝ := 51/50
def boostedQ (t:ℝ) (k:ℕ) := rel t k*tilt^(cas k)

theorem boosted_decay {t:ℝ} (ht:t∈band) (k:ℕ) (hk:2≤k) :
    boostedQ t (k+1)≤(1/2)*boostedQ t k := by
  have htl : lowerT≤t := ht.1
  have ht0 : 0<t := by unfold lowerT at htl;linarith
  have hx : 0≤tilt/t := by unfold tilt;positivity
  have hx' : tilt/t ≤4/5 := by
    apply (div_le_iff₀ ht0).2;unfold tilt lowerT at *;linarith
  have hK : 3≤cas k := by unfold cas;nlinarith
  have ef : cas (k+1)=cas k+(2*k+3) := by unfold cas;ring
  have hp : (tilt/t)^(2*k+3)≤(4/5:ℝ)^7 := by
    calc _ ≤ (4/5:ℝ)^(2*k+3) := pow_le_pow_left₀ hx hx' _
         _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hkr : (2:ℝ)≤k := by exact_mod_cast hk
  have hn : 0≤((k:ℝ)+2)/((k:ℝ)+1) := by positivity
  have hnr : ((k:ℝ)+2)/((k:ℝ)+1)≤4/3 := by apply (div_le_iff₀ (by positivity)).2;linarith
  have h2 := pow_le_pow_left₀ hn hnr 2
  have he : boostedQ t (k+1) =
      (((k:ℝ)+2)/((k:ℝ)+1))^2 * (tilt/t)^(2*k+3) * boostedQ t k := by
    unfold boostedQ
    rw [rel_physical ht0 (k+1) (by omega),rel_physical ht0 k hk,ef,pow_add t (cas k) (2*k+3),pow_add tilt (cas k) (2*k+3),div_pow tilt t (2*k+3)]
    push_cast;field_simp [ht0.ne',show (k:ℝ)+1≠0 by positivity];ring
  rw [he]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (rel_nonneg ht0.le _) (pow_nonneg (by norm_num [tilt]) _))
  exact (mul_le_mul h2 hp (pow_nonneg hx _) (by norm_num)).trans (by norm_num)

theorem boosted_majorant {t:ℝ} (ht:t∈band) (i:ℕ) :
    0≤boostedQ t (i+2) ∧ boostedQ t (i+2)≤(4/5:ℝ)*(1/2:ℝ)^i := by
  have htl : lowerT≤t := ht.1
  have ht0 : 0≤t := by unfold lowerT at htl;linarith
  refine ⟨mul_nonneg (rel_nonneg ht0 _) (pow_nonneg (by norm_num [tilt]) _),?_⟩
  induction i with
  | zero =>
    simp only [Nat.zero_add,pow_zero,mul_one]
    apply (mul_le_mul_of_nonneg_right (rel_antitone (by norm_num [lowerT]) htl 2) (pow_nonneg (by norm_num [tilt]) _)).trans
    norm_num [rel,lowerT,cas,tilt]
  | succ i ih =>
    have h := (boosted_decay ht (i+2) (by omega)).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
    rw [pow_succ];linarith only [h]

/-- Finite-product quantitative bound independent of the number D of included
levels. No unproved infinite-product or partition-function finiteness input. -/
theorem exponential_product {t:ℝ} (ht:t∈band) (D:ℕ) :
    (∏ i:Fin D,(1-boostedQ t (i.val+2))⁻¹) ≤ Real.exp 8 := by
  let u := fun i:Fin D=>boostedQ t (i.val+2)
  have h0 (i:Fin D) : 0≤u i := (boosted_majorant ht i.val).1
  have hmax (i:Fin D) : u i≤4/5 :=
    (boosted_majorant ht _).2.trans (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num)))
  have hp (i:Fin D) : 0<1-u i := by linarith [hmax i]
  have hlog (i:Fin D) : Real.log ((1-u i)⁻¹)≤5*u i := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (hp i))
    refine h.trans ?_
    rw [sub_le_iff_le_add,←one_div,div_le_iff₀ (hp i)]
    nlinarith [mul_nonneg (h0 i) (sub_nonneg.mpr (hmax i))]
  have hg := hasSum_geometric_of_lt_one (by norm_num:0≤(1/2:ℝ)) (by norm_num:(1/2:ℝ)<1)
  have hsum : (∑ i:Fin D,u i)≤8/5 := by
    calc _ ≤ ∑ i:Fin D,(4/5:ℝ)*(1/2:ℝ)^i.val := Finset.sum_le_sum (fun i _ => (boosted_majorant ht _).2)
         _ = (4/5:ℝ)*∑ i∈Finset.range D,(1/2:ℝ)^i := by rw [←Finset.mul_sum,Fin.sum_univ_eq_sum_range]
         _ ≤ _ := by
          have h := (hg.summable.sum_le_tsum (Finset.range D) (fun i _=>by positivity)).trans_eq hg.tsum_eq
          norm_num at h;linarith
  change (∏ i:Fin D,(1-u i)⁻¹)≤_
  rw [← Real.log_le_log_iff (Finset.prod_pos (fun i _=>inv_pos.mpr (hp i))) (Real.exp_pos _),Real.log_exp,
    Real.log_prod (fun i _ => (inv_pos.mpr (hp i)).ne')]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hlog i)
  rw [←Finset.mul_sum] at h;linarith

#print axioms boosted_majorant
#print axioms exponential_product
end LQG.Continuum.CenterResidue
