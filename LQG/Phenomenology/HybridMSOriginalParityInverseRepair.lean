import LQG.Phenomenology.HybridMSOriginalOddEnergyRepair
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! Actual decaying parity inverse of the original odd Λ₀ row, with
its true physical zero endpoint. The complex infinite parity sums are
proved to telescope; the absolute summability input is precisely the
earlier Green square-root source-tail estimate. -/
namespace LQG.Phenomenology.HybridMSOriginalParityInverseRepair
open HybridMSOriginalEnergyRepair (chi)
open scoped BigOperators
set_option maxHeartbeats 400000

noncomputable def parityTail (d : ℕ→ℂ) (n : ℕ) : ℂ :=
  -(∑' k : ℕ,d (n+1+2*k))
noncomputable def oddCharge (d : ℕ→ℂ) : ℂ := ∑' k : ℕ,d (1+2*k)
noncomputable def totalCharge (d : ℕ→ℂ) : ℂ := ∑' k : ℕ,d (k+1)
noncomputable def physicalChi (d : ℕ→ℂ) (n : ℕ) : ℂ :=
  if n=0 then 0 else parityTail d n

lemma paritySummable (d : ℕ→ℂ) (hd : Summable d) (n : ℕ) :
    Summable (fun k : ℕ=>d (n+1+2*k)) :=
  hd.comp_injective (show Function.Injective (fun k : ℕ=>n+1+2*k) by intro a b h; dsimp at h; omega)

/-- Exact infinite parity-tail inverse, including every term of the
original step-two reduced odd recurrence. -/
theorem actual_parity_telescope (d : ℕ→ℂ) (hd : Summable d) (n : ℕ) :
    parityTail d (n+2)-parityTail d n=d (n+1) := by
  have hs := (paritySummable d hd n).tsum_eq_zero_add
  have he : (∑' k : ℕ, d (n+1+2*(k+1))) = ∑' k : ℕ,d (n+2+1+2*k) := by
    apply tsum_congr
    intro k
    congr 1
    omega
  simp only [mul_zero,add_zero] at hs
  rw [he] at hs
  unfold parityTail
  rw [hs]
  abel

lemma physical_endpoint (d : ℕ→ℂ) : physicalChi d 0=0 := by simp [physicalChi]
lemma formal_endpoint (d : ℕ→ℂ) : parityTail d 0= -oddCharge d := by
  rfl

/-- The true first physical site differs from the formal decaying
parity inverse by precisely the original odd compatibility charge. -/
theorem actual_first_site_defect (d : ℕ→ℂ) (hd : Summable d) :
    physicalChi d 2-physicalChi d 0=d 1-oddCharge d := by
  have h := actual_parity_telescope d hd 0
  rw [formal_endpoint] at h
  simp only [Nat.zero_add] at h
  simp [physicalChi]
  linear_combination h

/-- Away from the single true endpoint, the original odd row recovers
the whole given source exactly. -/
theorem actual_physical_parity_row (d : ℕ→ℂ) (hd : Summable d) (n : ℕ) (hn : 1<n) :
    physicalChi d (n+1)-physicalChi d (n-1)=d n := by
  rw [physicalChi,physicalChi,if_neg (by omega),if_neg (by omega)]
  have h := actual_parity_telescope d hd (n-1)
  rw [show n-1+2=n+1 by omega,show n-1+1=n by omega] at h
  exact h

/-- The actual first physical reduced value is L−M, not a free
lower-volume boundary parameter. -/
theorem actual_parity_first_value (d : ℕ→ℂ) (hd : Summable d) :
    physicalChi d 1=oddCharge d-totalCharge d := by
  have ho : Summable (fun k : ℕ=>d (2*k+1)) :=
    hd.comp_injective (show Function.Injective (fun k : ℕ=>2*k+1) by intro a b h; change 2*a+1=2*b+1 at h; omega)
  have he : Summable (fun k : ℕ=>d (2*k+1+1)) :=
    hd.comp_injective (show Function.Injective (fun k : ℕ=>2*k+1+1) by intro a b h; change 2*a+1+1=2*b+1+1 at h; omega)
  have hs := tsum_even_add_odd (f:=fun k : ℕ=>d (k+1)) ho he
  have ht : (∑' k : ℕ,d (2*k+1))=oddCharge d := by
    unfold oddCharge
    apply tsum_congr
    intro k
    congr 1
    omega
  have ht2 : (∑' k : ℕ,d (2*k+1+1))= -parityTail d 1 := by
    unfold parityTail
    rw [neg_neg]
    apply tsum_congr
    intro k
    congr 1
    omega
  change (∑' k : ℕ,d (2*k+1))+(∑' k : ℕ,d (2*k+1+1))=totalCharge d at hs
  rw [ht,ht2] at hs
  simp only [physicalChi,one_ne_zero,if_false]
  linear_combination -hs

/-- The actual physical inverse geometry column corresponding to the
parity-tail solution, with the original endpoint forced to zero. -/
noncomputable def physicalInverse (d : ℕ→ℂ) (n : ℕ) : ℂ :=
  physicalChi d n/(Real.sqrt (n:ℝ):ℂ)
theorem actual_inverse_chi (d : ℕ→ℂ) (n : ℕ) :
    chi (physicalInverse d) n=physicalChi d n := by
  by_cases hn : n=0
  · simp [hn,chi,physicalInverse,physical_endpoint]
  have h : (Real.sqrt (n:ℝ):ℂ)≠0 :=
    by exact_mod_cast (Real.sqrt_pos.2 (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).ne'
  unfold chi physicalInverse
  field_simp [h]

noncomputable def Lambda (c : ℝ) (f : ℕ→ℂ) (n : ℕ) : ℂ :=
  Complex.I*(Real.sqrt c:ℂ)*(Real.sqrt (n:ℝ):ℂ)*(chi f (n+1)-chi f (n-1))

/-- Actual literal inverse physical row at the first site, written
with the exact original Λ coefficient and the exact source defect. -/
theorem actual_Lambda_first_defect (c : ℝ) (d : ℕ→ℂ) (hd : Summable d) :
    Lambda c (physicalInverse d) 1=
      Complex.I*(Real.sqrt c:ℂ)*d 1-Complex.I*(Real.sqrt c:ℂ)*oddCharge d := by
  unfold Lambda
  rw [actual_inverse_chi,actual_inverse_chi]
  norm_num [actual_first_site_defect d hd]
  ring

theorem actual_Lambda_other_rows (c : ℝ) (d : ℕ→ℂ) (hd : Summable d) (n : ℕ) (hn : 1<n) :
    Lambda c (physicalInverse d) n=
      Complex.I*(Real.sqrt c:ℂ)*(Real.sqrt (n:ℝ):ℂ)*d n := by
  unfold Lambda
  rw [actual_inverse_chi,actual_inverse_chi,actual_physical_parity_row d hd n hn]

#print axioms actual_parity_telescope
#print axioms actual_first_site_defect
#print axioms actual_parity_first_value
#print axioms actual_Lambda_first_defect
#print axioms actual_Lambda_other_rows
end LQG.Phenomenology.HybridMSOriginalParityInverseRepair
