import LQG.Continuum.ResidueKernel
/-! Quantitative tail control in the j=1 mod 3/2 active family of Han (33).
The first two active levels are k=2,5 (k twice the spin); k=3,4 are neutral.
The first omitted active level is k=8, not k=3. -/
noncomputable section
open Filter Real
open scoped BigOperators Topology
namespace LQG.Continuum.CenterResidue
open HanFace

def rel (t:ℝ) (k:ℕ) := ((k:ℝ)+1)^2/(4*t^(cas k-3))

theorem rel_nonneg {t:ℝ} (ht:0≤t) (k:ℕ) : 0≤rel t k := by unfold rel;positivity
theorem rel_antitone {s t:ℝ} (hs:0<s) (hst:s≤t) (k:ℕ) : rel t k≤rel s k := by
  unfold rel
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hst _) (by norm_num)

theorem rel_decay {t:ℝ} (ht:129/100≤t) (k:ℕ) (hk:8≤k) :
    rel t (k+3) ≤ (1/2)*rel t k := by
  have ht0 : 0<t := by linarith
  have ht1 : 1≤t := by linarith
  have hK : 3≤cas k := by unfold cas;nlinarith
  have hK' : 3≤cas (k+3) := by unfold cas;nlinarith
  have hd : cas (k+3)-3 = (cas k-3)+(6*k+15) := by
    have h : cas (k+3)=cas k+(6*k+15) := by unfold cas; ring
    omega
  have hr : rel t (k+3) =
      ((((k:ℝ)+4)/((k:ℝ)+1))^2/t^(6*k+15))*rel t k := by
    simp only [rel,hd,pow_add,Nat.cast_add,Nat.cast_ofNat]
    field_simp [ht0.ne',show (k:ℝ)+1≠0 by positivity];ring
  have hn : 0≤((k:ℝ)+4)/((k:ℝ)+1) := by positivity
  have hn' : ((k:ℝ)+4)/((k:ℝ)+1) ≤ 2 := by
    apply (div_le_iff₀ (by positivity)).2
    have : (8:ℝ)≤k := by exact_mod_cast hk
    linarith
  have hpow : (8:ℝ)≤t^(6*k+15) := by
    calc _ ≤ (129/100:ℝ)^9 := by norm_num
         _ ≤ t^9 := pow_le_pow_left₀ (by norm_num) ht 9
         _ ≤ _ := pow_le_pow_right₀ ht1 (by omega)
  rw [hr]
  apply mul_le_mul_of_nonneg_right _ (rel_nonneg ht0.le _)
  apply (div_le_iff₀ (pow_pos ht0 _)).2
  nlinarith [sq_nonneg (2-((k:ℝ)+4)/((k:ℝ)+1)),mul_nonneg (sub_nonneg.mpr hn') (add_nonneg hn (by norm_num : (0:ℝ)≤2))]

theorem rel_majorant {t:ℝ} (ht:129/100≤t) (n:ℕ) :
    rel t (3*n+8) ≤ (1/10000000:ℝ)*(1/2:ℝ)^n := by
  induction n with
  | zero =>
    simp only [Nat.mul_zero,Nat.zero_add,pow_zero,mul_one]
    exact (rel_antitone (by norm_num) ht 8).trans (by norm_num [rel,cas])
  | succ n ih =>
    rw [show 3*(n+1)+8=(3*n+8)+3 by omega]
    have h := (rel_decay ht (3*n+8) (by omega)).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
    rw [pow_succ]
    linarith only [h]

def packet (b:Bool) (t:ℝ) : ℕ → Triple
  | 0 => step (rel t 5) (step (rel t 2) (probe b t))
  | n+1 => step (rel t (3*n+8)) (packet b t n)

theorem packet_bounded (b:Bool) {t:ℝ} (ht:1≤t) (ht':t≤2) (n:ℕ) (r:Fin 3) :
    |packet b t n r|≤2 := by
  have hp : 0≤t := by linarith
  have hi : 0≤t⁻¹ := inv_nonneg.mpr hp
  have hi' : t⁻¹≤1 := (inv_le_one₀ (by linarith:0<t)).mpr ht
  induction n generalizing r with
  | zero =>
    apply step_bounded (rel_nonneg hp _) _ _ r
    intro y
    apply step_bounded (rel_nonneg hp _) _ _ y
    intro x
    unfold probe;split_ifs <;> simp_all [abs_of_nonneg] <;> linarith
  | succ n ih => exact step_bounded (rel_nonneg hp _) _ ih r

def jump (b:Bool) (t:ℝ) (r:Fin 3) (n:ℕ) := packet b t (n+1) r-packet b t n r
def remainder (n:ℕ) := (4/10000000:ℝ)*(1/2:ℝ)^n

theorem jump_bound (b:Bool) {t:ℝ} (ht:129/100≤t) (ht':t≤2) (r:Fin 3) (n:ℕ) :
    |jump b t r n|≤remainder n := by
  have ht1 : 1≤t := by linarith
  have h := step_change (M:=2) (rel_nonneg (by linarith : 0≤t) (3*n+8)) (by norm_num) _
    (packet_bounded b ht1 ht' n) r
  change |step _ _ r-packet b t n r|≤_
  unfold remainder
  linarith only [h,rel_majorant ht n]

#print axioms rel_majorant
#print axioms jump_bound
end LQG.Continuum.CenterResidue
