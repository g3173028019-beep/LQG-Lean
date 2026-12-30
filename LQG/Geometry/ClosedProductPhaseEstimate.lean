import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic

namespace LQG.Geometry.ClosedProductPhaseEstimate
noncomputable section
open Finset Complex
variable {ι:Type} [DecidableEq ι]

def z (a t:ℝ) : ℂ := (a:ℂ)+Complex.I*(t:ℂ)
def poly (s:Finset ι) (a:ℝ) (t:ι→ℝ) : ℂ := ∏i∈s,z a (t i)

theorem mul_re (a t:ℝ) (p:ℂ) : (z a t*p).re=a*p.re-t*p.im := by simp [z,Complex.mul_re,Complex.mul_im]
theorem mul_im (a t:ℝ) (p:ℂ) : (z a t*p).im=a*p.im+t*p.re := by simp [z,Complex.mul_re,Complex.mul_im]

theorem product_norm (s:Finset ι) (a:ℝ) (t:ι→ℝ) (h:∀i∈s,‖z a (t i)‖≤1) : ‖poly s a t‖≤1 := by
  unfold poly
  rw [norm_prod]
  exact prod_le_one₀ (fun i _=>norm_nonneg _) h

theorem product_insert (s:Finset ι) (j:ι) (hj:j∉s) (a:ℝ) (t:ι→ℝ) : poly (insert j s) a t=z a (t j)*poly s a t := by simp [poly,prod_insert hj]

theorem product_estimates (s:Finset ι) (a ρ:ℝ) (t:ι→ℝ) (ha:|a|≤1) (hρ:0≤ρ)
    (ht:∀i∈s,|t i|≤ρ) (hn:∀i∈s,‖z a (t i)‖≤1) :
    |(poly s a t).im|≤(s.card:ℝ)*ρ ∧
    |(poly s a t).re-a^s.card|≤(s.card:ℝ)^2*ρ^2 ∧
    |(poly s a t).im-a^(s.card-1)*(∑i∈s,t i)|≤(s.card:ℝ)^3*ρ^3 := by
  induction s using Finset.induction_on with
  | empty=>simp [poly]
  | insert j s hj ih=>
    have htS:∀i∈s,|t i|≤ρ := fun i hi=>ht i (mem_insert_of_mem hi)
    have hnS:∀i∈s,‖z a (t i)‖≤1 := fun i hi=>hn i (mem_insert_of_mem hi)
    obtain ⟨hI,hR,hP⟩:=ih htS hnS
    let q:=poly s a t
    let k:ℝ:=s.card
    have hJ:|t j|≤ρ := ht j (mem_insert_self _ _)
    have hqn:‖q‖≤1 := product_norm s a t hnS
    have hqr:|q.re|≤1 := (Complex.abs_re_le_norm q).trans hqn
    simp only [product_insert s j hj,card_insert_of_notMem hj,sum_insert hj,mul_re,mul_im,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    change |a*q.im+t j*q.re|≤(k+1)*ρ ∧ |a*q.re-t j*q.im-a^(s.card+1)|≤(k+1)^2*ρ^2 ∧ |a*q.im+t j*q.re-a^s.card*(t j+∑i∈s,t i)|≤(k+1)^3*ρ^3
    refine ⟨?_,?_,?_⟩
    · calc
        _≤|a*q.im|+|t j*q.re| := abs_add_le _ _
        _≤1*(k*ρ)+ρ*1 := by
          rw [abs_mul,abs_mul]
          exact add_le_add (mul_le_mul ha hI (abs_nonneg _) (by norm_num)) (mul_le_mul hJ hqr (abs_nonneg _) hρ)
        _=_ := by ring
    · have he:a*q.re-t j*q.im-a^(s.card+1)=a*(q.re-a^s.card)-t j*q.im := by rw [pow_succ];ring
      rw [he]
      calc
        _≤|a*(q.re-a^s.card)|+|t j*q.im| := abs_sub _ _
        _≤1*(k^2*ρ^2)+ρ*(k*ρ) := by
          rw [abs_mul,abs_mul]
          exact add_le_add (mul_le_mul ha hR (abs_nonneg _) (by norm_num)) (mul_le_mul hJ hI (abs_nonneg _) hρ)
        _≤_ := by nlinarith only [mul_nonneg (show 0≤k+1 by positivity) (sq_nonneg ρ)]
    · by_cases hs:s=∅
      · subst s
        simp [q,poly,k] <;> positivity
      · have hk:0<s.card:=card_pos.mpr (nonempty_iff_ne_empty.mpr hs)
        have hpow:a^s.card=a*a^(s.card-1) := by
          calc
            _=a^(s.card-1+1) := by congr 1;omega
            _=_ := pow_succ' a _
        have he:a*q.im+t j*q.re-a^s.card*(t j+∑i∈s,t i)=a*(q.im-a^(s.card-1)*(∑i∈s,t i))+t j*(q.re-a^s.card) := by linear_combination -(∑i∈s,t i)*hpow
        rw [he]
        calc
          _≤|a*(q.im-a^(s.card-1)*(∑i∈s,t i))|+|t j*(q.re-a^s.card)| := abs_add_le _ _
          _≤1*(k^3*ρ^3)+ρ*(k^2*ρ^2) := by
            rw [abs_mul,abs_mul]
            exact add_le_add (mul_le_mul ha hP (abs_nonneg _) (by norm_num)) (mul_le_mul hJ hR (abs_nonneg _) hρ)
          _≤_ := by nlinarith only [mul_nonneg (show 0≤2*k^2+3*k+1 by positivity) (pow_nonneg hρ 3)]

#print axioms product_norm
#print axioms product_estimates
end
end LQG.Geometry.ClosedProductPhaseEstimate
