import LQG.Continuum.CenterExponentialError
/-! Explicit exponential convergence of both actual, separately normalized
central amplitudes at Casimir cutoff 3m+1. The vacuum subtraction, moving
number of species, and the tail of the residue transfer are all retained. -/
noncomputable section
open Filter Real
open scoped BigOperators Topology
namespace LQG.Continuum.CenterResidue
def rate : ℝ := tilt⁻¹
def envelope : ℝ := 6*exp 8+3

theorem packet_tail (b:Bool) {t:ℝ} (ht:t∈band) (r:Fin 3) (n:ℕ) :
    |allMean b t r-packet b t n r| ≤ (8/10000000:ℝ)*(1/2:ℝ)^n := by
  let C : ℝ := 8/10000000
  let p : ℝ := 1/2
  have h1 : 129/100≤t := by have h:=ht.1;unfold lowerT at h;linarith
  have h2 : t≤2 := by have h:=ht.2;unfold upperT at h;linarith
  have h (i:ℕ) : |packet b t (i+n) r-packet b t n r|≤C*(p^n-p^(i+n)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have d := jump_bound b h1 h2 r (i+n)
      rw [show i+1+n=(i+n)+1 by omega]
      calc _ ≤ |packet b t ((i+n)+1) r-packet b t (i+n) r|+|packet b t (i+n) r-packet b t n r| := abs_sub_le _ _ _
           _ ≤ remainder (i+n) + C*(p^n-p^(i+n)) := add_le_add d ih
           _ = _ := by unfold remainder C p;rw [pow_succ];ring
  have hl := (((converge_modes b ht r).comp (tendsto_add_atTop_nat n)).sub (tendsto_const_nhds (x:=packet b t n r))).abs
  apply le_of_tendsto' hl
  intro i
  exact (h i).trans (by have hp : 0≤p^(i+n) := by unfold p;positivity
                        unfold C;linarith)

theorem real_species (b:Bool) {t:ℝ} (ht:t∈band) {m:ℕ} (hm:2≤m) :
    phys (3*m) t (probe b t)=packet b t (m-2) := by
  let n:=m-2
  rw [show 3*m=((3*n+4)+1)+1 by dsimp [n];omega,phys_step _ ht,phys_step _ ht,physical_packet n ht b]
  simp [Nat.add_mod,Nat.mul_mod,n]

theorem adjusted_cut_error (b:Bool) {t:ℝ} (ht:t∈band) (m:ℕ) :
    |adjusted b t m - phys (3*m) t (probe b t) 0|≤err m*exp 8+2*(1/2:ℝ)^m := by
  let y:=sgn b*t^3
  let P:=measureFactor (fug t (3*m))
  let v := (1-y⁻¹)*P/y^m
  have ht1 : 1<t := by have h:=ht.1;unfold lowerT at h;linarith
  have hP : 0<P ∧ P≤1 := product_positive (fun i=>rel_lt_one ht _ (by omega))
  have hrec : |y⁻¹|≤1/2 := receipt_bound b ht
  have hv0 : |1-y⁻¹|≤2 := (abs_sub _ _).trans (by rw [abs_one];linarith)
  have hv : |v|≤2*(1/2:ℝ)^m := by
    dsimp only [v];rw [div_eq_mul_inv,←inv_pow,abs_mul,abs_mul,abs_pow,abs_of_pos hP.1]
    exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) hP.2).trans hv0)
      (pow_le_pow_left₀ (abs_nonneg _) hrec _) (pow_nonneg (abs_nonneg _) _) (by norm_num)
  have h := normalized_identity b ht1 m
  have he := residual_expectation_error b ht m (3*m)
  rw [←h] at he
  change |adjusted b t m+v-phys (3*m) t (probe b t) 0|≤_ at he
  calc _ = |(adjusted b t m+v-phys (3*m) t (probe b t) 0)-v| := by congr 1;ring
       _ ≤ _ := abs_sub _ _
       _ ≤ _ := add_le_add he hv

private theorem err_decay (m:ℕ) : err m≤6*rate^m := by
  have h : (1/2:ℝ)≤rate^2 := by norm_num [rate,tilt]
  have hp := pow_le_pow_left₀ (by norm_num:0≤(1/2:ℝ)) h (m/2)
  have hp' : (1/2:ℝ)^(m/2)≤2*rate^m := by
    rw [←pow_mul] at hp
    rcases (show m=2*(m/2) ∨ m=2*(m/2)+1 by omega) with hEven|hOdd
    · rw [←hEven] at hp
      linarith [show 0≤rate^m by unfold rate tilt;positivity]
    · have hro : rate^m=rate^(2*(m/2))*rate := by conv_lhs => rw [hOdd,pow_succ]
      rw [hro];apply hp.trans
      have h1 : 1≤2*rate := by norm_num [rate,tilt]
      have h2:=mul_le_mul_of_nonneg_left h1 (show 0≤rate^(2*(m/2)) by unfold rate tilt;positivity)
      linarith
  unfold err;change 2*_+2*rate^m≤_;linarith

/-- A common explicit envelope on the bracket, independent of spin cutoff or
the sign of the center. It is intentionally conservative at modest m. -/
theorem adjusted_exponential (b:Bool) {t:ℝ} (ht:t∈band) {m:ℕ} (hm:2≤m) :
    |adjusted b t m-allMean b t 0| ≤ envelope*rate^m := by
  have h := adjusted_cut_error b ht m
  rw [real_species b ht hm] at h
  have hd := packet_tail b ht 0 (m-2)
  have hp := pow_le_pow_left₀ (by norm_num:0≤(1/2:ℝ)) (by norm_num [rate,tilt]:(1/2:ℝ)≤rate) m
  have he := mul_le_mul_of_nonneg_right (err_decay m) (exp_pos 8).le
  have hg : (1/2:ℝ)^(m-2)=4*(1/2:ℝ)^m := by
    have hw : (1/2:ℝ)^m=(1/2:ℝ)^(m-2)*(1/2:ℝ)^2 := by rw [←pow_add,Nat.sub_add_cancel hm]
    rw [hw];ring
  calc _ ≤ |adjusted b t m-packet b t (m-2) 0| + |packet b t (m-2) 0-allMean b t 0| := abs_sub_le _ _ _
       _ ≤ err m*exp 8 + 2*(1/2:ℝ)^m+(8/10000000:ℝ)*(1/2:ℝ)^(m-2) := add_le_add h (by simpa only [abs_sub_comm] using hd)
       _ ≤ _ := by rw [hg];unfold envelope;linarith only [he,hp,show 0≤rate^m by unfold rate tilt;positivity]

theorem adjusted_tendsto (b:Bool) {t:ℝ} (ht:t∈band) :
    Tendsto (fun m:ℕ=>adjusted b t m) atTop (𝓝 (allMean b t 0)) := by
  have hr := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num [rate,tilt]:0≤rate) (by norm_num [rate,tilt]:rate<1)
  have he := hr.const_mul envelope
  have h := squeeze_zero' (Eventually.of_forall (fun m => abs_nonneg (adjusted b t m-allMean b t 0)))
    ((eventually_ge_atTop (2:ℕ)).mono (fun m hm => adjusted_exponential b ht hm)) (by simpa using he)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using h)
#print axioms adjusted_exponential
#print axioms adjusted_tendsto
end LQG.Continuum.CenterResidue
