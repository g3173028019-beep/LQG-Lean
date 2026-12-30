import LQG.Continuum.Condensation
import LQG.Continuum.Center
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
/-! Uniform SU(2) class-character control at *all* spins and angles.
The k(k+2)/6 coefficient of 1−U_k(cos u)/(k+1) is sharp to quadratic order;
there is no restriction to a fixed representation or to a formal Taylor jet. -/
noncomputable section
open Polynomial Real
open scoped BigOperators
namespace LQG.Continuum.Angular
open HanFace Transfer

def factor (k:ℕ) (x:ℝ) := (Chebyshev.U ℝ k).eval x/((k:ℝ)+1)
def packet {A:ℕ} (n:Occupation A) (x:ℝ) := ∏ i:Fin A, (factor (i.val+1) x)^(n i).val

private theorem raw_step (k:ℕ) (u:ℝ) :
    (Chebyshev.U ℝ (k+2:ℕ)).eval (cos u)= (Chebyshev.U ℝ k).eval (cos u)+2*cos (((k:ℝ)+2)*u) := by
  have h := congrArg (fun q:ℝ[X]=>q.eval (cos u)) (Chebyshev.two_mul_T_eq_U_sub_U ℝ (k:ℤ))
  simp only [eval_mul,eval_ofNat,eval_sub,Chebyshev.T_real_cos] at h
  push_cast at h ⊢;linarith

private theorem raw_bounds (k:ℕ) (u:ℝ) :
    |(Chebyshev.U ℝ k).eval (cos u)|≤(k:ℝ)+1 ∧
    (k:ℝ)+1-(Chebyshev.U ℝ k).eval (cos u)≤((k:ℝ)+1)*(k:ℝ)*((k:ℝ)+2)*u^2/6 := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num
  | one =>
    simp only [Nat.cast_one,Int.natCast_one,Chebyshev.U_one,eval_mul,eval_ofNat,eval_X]
    have h:=abs_cos_le_one u
    have h':=one_sub_sq_div_two_le_cos (x:=u)
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)];constructor <;> linarith
  | more k ih _ =>
    rw [raw_step]
    push_cast
    constructor
    · apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_nonneg (by norm_num:(0:ℝ)≤2)]
      linarith [ih.1,abs_cos_le_one (((k:ℝ)+2)*u)]
    · have h:=one_sub_sq_div_two_le_cos (x:=((k:ℝ)+2)*u)
      nlinarith only [ih.2,h]

theorem normalized_bounds (k:ℕ) (u:ℝ) :
    |factor k (cos u)|≤1 ∧ |factor k (cos u)-1|≤(cas k:ℝ)*u^2/6 := by
  have h:=raw_bounds k u
  have hk : 0<(k:ℝ)+1 := by positivity
  have h1 : factor k (cos u)≤1 := by
    unfold factor;rw [div_le_one hk];exact (le_abs_self _).trans h.1
  refine ⟨?_,?_⟩
  · unfold factor;rw [abs_div,abs_of_pos hk,div_le_one hk];exact h.1
  · rw [abs_of_nonpos (sub_nonpos.mpr h1)]
    unfold factor cas;push_cast
    apply (le_div_iff₀ (by norm_num:(0:ℝ)<6)).2
    field_simp [hk.ne'];nlinarith only [h.2]

theorem factor_one (x:ℝ) : factor 1 x=x := by norm_num [factor,Chebyshev.U_one]

theorem factor_center (k:ℕ) (x:ℝ) : factor k (-x)=(-1:ℝ)^(cas k)*factor k x := by
  simp [factor,Chebyshev.U_eval_neg,center_cas_parity,mul_div_assoc]

theorem packet_center {A:ℕ} (n:Occupation A) (x:ℝ) :
    packet n (-x)=(-1:ℝ)^(energy n)*packet n x := by
  simp only [packet,factor_center,mul_pow,Finset.prod_mul_distrib,←pow_mul,energy,
    Finset.prod_pow_eq_pow_sum,Nat.mul_comm]

theorem kernel_packet {A:ℕ} (l:ℝ) (n:Occupation A) (x:ℝ) :
    (stack l n).eval x=weight l n*packet n x := by
  unfold stack weight packet
  rw [eval_prod,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl;intro i _
  rw [eval_pow,←mul_pow]
  congr 1
  simp only [strand,eval_mul,eval_C,factor,Nat.cast_add,Nat.cast_one]
  have hpos : (0:ℝ)<(i.val:ℝ)+1+1 := by positivity
  field_simp [hpos.ne'];ring

theorem face_as_mean (l:ℝ) (A:ℕ) (x:ℝ) :
    (face l A).eval x/(face l A).eval 1 = mean l A (fun n=>packet n x) := by
  unfold mean
  apply congrArg (fun v:ℝ=>v/(face l A).eval 1)
  unfold face moment;simp only [eval_finsetSum,kernel_packet]
  apply Finset.sum_congr rfl;intros;ring

theorem pow_diff {x:ℝ} (hx:|x|≤1) (n:ℕ) : |x^n-1|≤(n:ℝ)*|x-1| := by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [pow_succ]
    calc _ = |x^n*(x-1)+(x^n-1)| := by congr 1;ring
         _ ≤ _ := abs_add_le _ _
         _ ≤ |x-1|+(n:ℝ)*|x-1| := add_le_add (by rw [abs_mul,abs_pow];exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)) ih
         _ = _ := by push_cast;ring

theorem product_diff {ι:Type*} (s:Finset ι) (a:ι→ℝ) (ha:∀i∈s,|a i|≤1) :
    |(∏i∈s,a i)-1|≤∑i∈s,|a i-1| := by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | insert k s hk ih =>
    rw [Finset.prod_insert hk,Finset.sum_insert hk]
    have hp : |∏i∈s,a i|≤1 := by
      rw [Finset.abs_prod];exact Finset.prod_le_one₀ (fun i _=>abs_nonneg _) (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    calc _ = |(a k-1)*(∏i∈s,a i)+((∏i∈s,a i)-1)| := by congr 1;ring
         _ ≤ _ := abs_add_le _ _
         _ ≤ _ := add_le_add (by rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) hp)
           (ih (fun i hi=>ha i (Finset.mem_insert_of_mem hi)))
#print axioms normalized_bounds
#print axioms face_as_mean
end LQG.Continuum.Angular
