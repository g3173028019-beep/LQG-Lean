import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import LQG.SpinFoam.RepairHanPureIntegral

/-! Exact Han closed-face polynomial for the original standard
dimension weight times m wedge normalizations. The actual independent
doubled spin n contributes (n+1)^(m+1), and the coefficients of its
exponential generating transform are the shifted Stirling numbers. -/
namespace LQG.SpinFoam.RepairHanFacePolynomial
open Finset
noncomputable section

def coeff : ℕ→ℕ→ℕ
  | 0, r => if r=0 then 1 else 0
  | m+1, r => (r+1)*coeff m r + if r=0 then 0 else coeff m (r-1)

lemma coeff_beyond {m r : ℕ} (h : m<r) : coeff m r=0 := by
  induction m generalizing r with
  | zero => simp [coeff,show r≠0 by omega]
  | succ m ih =>
    rw [coeff,ih (by omega : m<r),if_neg (by omega : r≠0),ih (by omega : m<r-1)]
    simp

lemma descStep (n r : ℕ) :
    (n+1)*n.descFactorial r=(r+1)*n.descFactorial r+n.descFactorial (r+1) := by
  rw [Nat.descFactorial_succ]
  by_cases h : r≤n
  · rw [←add_mul,show r+1+(n-r)=n+1 by omega]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
    simp

/-- Falling-factorial basis of the true (d_j)^(m+1) moment, with no
numerical assumption about any particular m. -/
theorem physical_power_expansion (m n : ℕ) :
    (n+1)^m = ∑ r ∈ range (m+1),coeff m r*n.descFactorial r := by
  induction m with
  | zero => simp [coeff]
  | succ m ih =>
    rw [pow_succ',ih,mul_sum]
    have hc (r : ℕ) :
        (n+1)*(coeff m r*n.descFactorial r)=
          (r+1)*coeff m r*n.descFactorial r+coeff m r*n.descFactorial (r+1) := by
      rw [mul_left_comm,descStep,mul_add]
      ring
    simp_rw [hc,sum_add_distrib]
    conv_rhs =>
      arg 2
      intro r
      rw [coeff,add_mul]
    rw [sum_add_distrib]
    have h1 : (∑ r ∈ range (m+1+1),(r+1)*coeff m r*n.descFactorial r)=
        ∑ r ∈ range (m+1),(r+1)*coeff m r*n.descFactorial r := by
      rw [sum_range_succ,coeff_beyond (by omega : m<m+1)]
      simp
    have h2 : (∑ r ∈ range (m+1+1),(if r=0 then 0 else coeff m (r-1))*n.descFactorial r)=
        ∑ r ∈ range (m+1),coeff m r*n.descFactorial (r+1) := by
      rw [sum_range_succ']
      simp
    rw [h1,h2]

def descTerm (z : ℂ) (r n : ℕ) : ℂ :=
  (n.descFactorial r:ℂ)*z^n/(n.factorial:ℂ)

lemma descTerm_zero (z : ℂ) {r n : ℕ} (hn : n<r) : descTerm z r n=0 := by
  unfold descTerm
  rw [Nat.descFactorial_eq_zero_iff_lt.mpr hn]
  simp

lemma descTerm_shift (z : ℂ) (r n : ℕ) :
    descTerm z r (n+r)=z^r*(z^n/(n.factorial:ℂ)) := by
  have h := Nat.factorial_mul_descFactorial (n:=n+r) (k:=r) (Nat.le_add_left r n)
  rw [Nat.add_sub_cancel_right] at h
  have he : (n.factorial:ℂ)*((n+r).descFactorial r:ℂ)=((n+r).factorial:ℂ) := by exact_mod_cast h
  unfold descTerm
  rw [←he,pow_add]
  have hpos : (n.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hd : ((n+r).descFactorial r:ℂ)≠0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.descFactorial_pos.mpr (Nat.le_add_left r n))
  field_simp
  <;> ring

lemma exp_hasSum (z : ℂ) :
    HasSum (fun n : ℕ=>z^n/(n.factorial:ℂ)) (Complex.exp z) := by
  simpa [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp z

lemma desc_summable (z : ℂ) (r : ℕ) : Summable (descTerm z r) := by
  apply (summable_nat_add_iff r).1
  simpa only [descTerm_shift] using (exp_hasSum z).summable.mul_left (z^r)

/-- Exact entire complex exponential transform of a single falling
factorial. The omitted finite prefix really is zero. -/
theorem desc_tsum (z : ℂ) (r : ℕ) :
    (∑' n,descTerm z r n)=z^r*Complex.exp z := by
  rw [← (desc_summable z r).sum_add_tsum_nat_add r]
  have hz : (∑ n ∈ range r,descTerm z r n)=0 :=
    sum_eq_zero fun n hn=>descTerm_zero z (mem_range.mp hn)
  rw [hz,zero_add]
  simp_rw [descTerm_shift]
  rw [tsum_mul_left,(exp_hasSum z).tsum_eq]

def P (m : ℕ) (z : ℂ) : ℂ := ∑ r ∈ range (m+1),(coeff m r:ℂ)*z^r

/-- Untruncated exponential generating transform of the physical face
weight, not only a finite polynomial identity. Every integer m allowed. -/
theorem physical_poisson_transform (m : ℕ) (z : ℂ) :
    HasSum (fun n : ℕ=>((n:ℂ)+1)^m*z^n/(n.factorial:ℂ))
      (Complex.exp z * P m z) := by
  have he (n : ℕ) : ((n:ℂ)+1)^m*z^n/(n.factorial:ℂ)=
      ∑ r ∈ range (m+1),(coeff m r:ℂ)*descTerm z r n := by
    have h : ((n:ℂ)+1)^m=∑ r ∈ range (m+1),(coeff m r:ℂ)*(n.descFactorial r:ℂ) := by
      exact_mod_cast physical_power_expansion m n
    rw [h,sum_mul,sum_div]
    apply sum_congr rfl
    intro r _
    unfold descTerm
    ring
  have hsum (r : ℕ) :
      HasSum (fun n=>(coeff m r:ℂ)*descTerm z r n)
        ((coeff m r:ℂ)*(z^r*Complex.exp z)) := by
    rw [←desc_tsum]
    exact (desc_summable z r).hasSum.mul_left _
  have h := hasSum_sum (s:=range (m+1)) (fun r _=>hsum r)
  convert h using 1
  · funext n
    exact he n
  · unfold P
    rw [mul_sum]
    exact sum_congr rfl (fun r _=>by ring)

/-- Original closed face has ONE ordinary dimension and one per wedge. -/
def closedFaceWeight (wedgeCount n : ℕ) : ℕ := (n+1)^(wedgeCount+1)
theorem native_four_poisson (z : ℂ) :
    HasSum (fun n : ℕ=>(closedFaceWeight 4 n:ℂ)*z^n/(n.factorial:ℂ))
      (Complex.exp z*(1+31*z+90*z^2+65*z^3+15*z^4+z^5)) := by
  have h := physical_poisson_transform 5 z
  convert h using 1
  · funext n
    simp [closedFaceWeight]
  · unfold P
    norm_num [sum_range_succ,coeff]

theorem native_six_poisson (z : ℂ) :
    HasSum (fun n : ℕ=>(closedFaceWeight 6 n:ℂ)*z^n/(n.factorial:ℂ))
      (Complex.exp z*(1+127*z+966*z^2+1701*z^3+1050*z^4+266*z^5+28*z^6+z^7)) := by
  have h := physical_poisson_transform 7 z
  convert h using 1
  · funext n
    simp [closedFaceWeight]
  · unfold P
    norm_num [sum_range_succ,coeff]

#print axioms physical_power_expansion
#print axioms desc_tsum
#print axioms physical_poisson_transform
#print axioms native_four_poisson
#print axioms native_six_poisson
end
end LQG.SpinFoam.RepairHanFacePolynomial
