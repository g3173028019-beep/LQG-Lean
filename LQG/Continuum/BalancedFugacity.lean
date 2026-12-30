import LQG.Continuum.ResidueTail
/-! Rational enclosure for at least one balanced fugacity of Han's all-mode
asymptotic center functional (33). Finite m, uniqueness of the crossing,
and convergence rate of the original signed face are distinct issues. -/
noncomputable section
open Filter Real Set
open scoped BigOperators Topology
namespace LQG.Continuum.CenterResidue
open HanFace

def lowerT : ℝ := 129052/100000
def upperT : ℝ := 129053/100000
def band := Icc lowerT upperT
def allMean (b:Bool) (t:ℝ) (r:Fin 3) :=
  packet b t 0 r+∑' n:ℕ,jump b t r n

private theorem in_band {t:ℝ} (ht:t∈band) : 129/100≤t ∧ t≤2 := by
  obtain ⟨h1,h2⟩ := ht
  norm_num [lowerT,upperT] at h1 h2;constructor <;> linarith

theorem remainder_hasSum : HasSum remainder (8/10000000:ℝ) := by
  have h := (hasSum_geometric_of_lt_one (by norm_num:0≤(1/2:ℝ)) (by norm_num:(1/2:ℝ)<1)).mul_left (4/10000000:ℝ)
  change HasSum (fun n:ℕ => (4/10000000:ℝ)*(1/2:ℝ)^n) (8/10000000:ℝ)
  norm_num at h ⊢;exact h

theorem converge_modes (b:Bool) {t:ℝ} (ht:t∈band) (r:Fin 3) :
    Tendsto (fun n:ℕ => packet b t n r) atTop (𝓝 (allMean b t r)) := by
  have h := in_band ht
  have hs : Summable (jump b t r) := Summable.of_norm_bounded remainder_hasSum.summable
    (fun n => by simpa [Real.norm_eq_abs] using jump_bound b h.1 h.2 r n)
  have tel (N:ℕ) : packet b t 0 r+∑ j∈Finset.range N,jump b t r j=packet b t N r := by
    induction N with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ,←add_assoc,ih,jump];ring
  have hs' := (tendsto_const_nhds (x:=packet b t 0 r)).add hs.hasSum.tendsto_sum_nat
  simpa only [tel,allMean] using hs'

theorem uniform_error (b:Bool) {t:ℝ} (ht:t∈band) (r:Fin 3) :
    |allMean b t r-packet b t 0 r|≤8/10000000 := by
  have h := in_band ht
  simpa [allMean,Real.norm_eq_abs] using tsum_of_norm_bounded remainder_hasSum
    (f:=jump b t r) (fun n => by simpa [Real.norm_eq_abs] using jump_bound b h.1 h.2 r n)

private theorem contin_rel (k:ℕ) : ContinuousOn (fun t => rel t k) band := by
  unfold rel
  have hn : ContinuousOn (fun _:ℝ => ((k:ℝ)+1)^2) band := continuousOn_const
  have hd : ContinuousOn (fun t:ℝ => 4*t^(cas k-3)) band :=
    (continuous_const.mul (continuous_id.pow _)).continuousOn
  apply hn.div hd
  intro x hx;have h:= (in_band hx).1
  exact mul_ne_zero (by norm_num : (4:ℝ)≠0) (pow_ne_zero _ (by linarith : x≠0))

private theorem contin_step {q:ℝ→ℝ} {f:ℝ→Triple} (hq:ContinuousOn q band)
    (hf:∀ r,ContinuousOn (fun x=>f x r) band) (r:Fin 3) :
    ContinuousOn (fun x => step (q x) (f x) r) band := by
  unfold step
  apply ContinuousOn.div (( (hf r).add (hq.mul (hf (r+1)))).add ((hq.pow 2).mul (hf (r+2))))
    ((continuousOn_const.add hq).add (hq.pow 2))
  intro t _; change 1+q t+(q t)^2≠0; nlinarith [sq_nonneg (q t+1/2)]

theorem packet_continuous (b:Bool) (n:ℕ) (r:Fin 3) :
    ContinuousOn (fun t => packet b t n r) band := by
  induction n generalizing r with
  | zero =>
    apply contin_step (contin_rel 5)
    intro y;apply contin_step (contin_rel 2)
    intro z
    have hne : ∀ x∈band,(id x:ℝ)≠0 := fun x hx => by
      have h := (in_band hx).1;dsimp;linarith
    unfold probe;split_ifs <;> first | exact continuousOn_const |
      exact continuousOn_const.mul (continuousOn_id.inv₀ hne) |
      exact continuousOn_const.mul continuousOn_id
  | succ n ih => exact contin_step (contin_rel _) ih r

theorem all_continuous (b:Bool) (r:Fin 3) : ContinuousOn (fun t => allMean b t r) band := by
  apply (packet_continuous b 0 r).add
  apply continuousOn_tsum (fun n => (packet_continuous b (n+1) r).sub (packet_continuous b n r)) remainder_hasSum.summable
  intro n t ht
  simpa [Real.norm_eq_abs,jump] using jump_bound b (in_band ht).1 (in_band ht).2 r n

private theorem packet_floor (t:ℝ) (ht:t∈band) (n:ℕ) (r:Fin 3) :
    1/2 ≤ packet false t n r := by
  obtain ⟨h1,h2⟩ := in_band ht
  have ht0 : 0<t := by linarith
  have hf (q:ℝ) (hq:0≤q) (f:Triple) (h:∀i,1/2≤f i) (i:Fin 3) : 1/2≤step q f i := by
    unfold step;apply (le_div_iff₀ (by positivity)).2
    nlinarith [h i,mul_le_mul_of_nonneg_left (h (i+1)) hq,mul_le_mul_of_nonneg_left (h (i+2)) (sq_nonneg q)]
  induction n generalizing r with
  | zero =>
    apply hf _ (rel_nonneg ht0.le _) _ _ r;intro a
    apply hf _ (rel_nonneg ht0.le _) _ _ a;intro d
    have hinv : 1/2≤t⁻¹ := by rw [←one_div];exact one_div_le_one_div_of_le ht0 h2
    fin_cases d <;> norm_num [probe] <;> linarith
  | succ n ih => exact hf _ (rel_nonneg ht0.le _) _ ih r

def eta (t:ℝ) := (t^3-1)/(t^3+1)*(allMean true t 0 / allMean false t 0)

theorem denominator_lower {t:ℝ} (ht:t∈band) : 1/2≤allMean false t 0 :=
  ge_of_tendsto' (converge_modes false ht 0) (fun n => packet_floor t ht n 0)

/-- Certified signs without a floating point root finder. First two active
modes summed exactly; every remaining mode changes the mean by < 8e−7. -/
private theorem two_mode_signs :
    packet true lowerT 0 0 < -1/100000 ∧ 1/100000 < packet true upperT 0 0 := by
  constructor <;> norm_num [packet,step,probe,rel,cas,lowerT,upperT,Fin.reduceFinMk]

theorem balanced_exists :
    ∃ t∈band, eta t=0 ∧ (5373215/10000000:ℝ)<t^3/4 ∧ t^3/4<(5373341/10000000:ℝ) := by
  have hab : lowerT≤upperT := by norm_num [lowerT,upperT]
  have lo := abs_le.mp (uniform_error true (left_mem_Icc.mpr hab) 0)
  have hi := abs_le.mp (uniform_error true (right_mem_Icc.mpr hab) 0)
  have hz : (0:ℝ)∈Icc (allMean true lowerT 0) (allMean true upperT 0) := by
    constructor <;> linarith [two_mode_signs.1,two_mode_signs.2]
  obtain ⟨t,ht,h0⟩ := intermediate_value_Icc hab (all_continuous true 0) hz
  refine ⟨t,ht,by simp [eta,h0],?_,?_⟩
  · have h1 := pow_le_pow_left₀ (by norm_num [lowerT] : 0≤lowerT) ht.1 3
    norm_num [lowerT] at h1
    linarith
  · have hlow := (in_band ht).1
    have h2 := pow_le_pow_left₀ (by linarith:0≤t) ht.2 3
    norm_num [upperT] at h2
    linarith

#print axioms converge_modes
#print axioms uniform_error
#print axioms balanced_exists
end LQG.Continuum.CenterResidue
