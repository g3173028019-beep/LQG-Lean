import LQG.Phenomenology.HorizonAllSpinFusion

/-! # Exact finite-k spherical block count, any ordered spin list
Input: the finite-level trivalent SU(2) rule, allowed puncture labels
0,…,k. The output is a count of a fusion tree with the specified labels
and exterior charge, ranging exactly over permitted internal lines. The
canonical exterior charge of the unmarked complement is the vacuum.
-/
namespace LQG.Phenomenology.Horizon.AllSpin

open LQG.Phenomenology.Horizon
open scoped BigOperators
noncomputable section

/-- Number of admissible fusion trees starting at charge c and ending in
the vacuum after the listed punctures. Labels are doubled spins. -/
def blocks (k : ℕ) : List ℕ→ℕ→ℕ
  | [], c => if c=0 then 1 else 0
  | a::as,c => ∑j ∈ Finset.range (width k a c+1),blocks k as (output a c j)

def weight (k d : ℕ) (as : List ℕ) :=
  mode k d 0 * (as.map (character k d)).prod

def spectral (k : ℕ) (as : List ℕ) (c : ℕ) : ℝ :=
  2/((k:ℝ)+2)*∑d ∈ Finset.range (k+1),weight k d as*mode k d c

private theorem step {k a c : ℕ} (ha : a≤k) (hc : c≤k) (as : List ℕ) :
    ∑j ∈ Finset.range (width k a c+1),spectral k as (output a c j)=spectral k (a::as) c := by
  unfold spectral
  rw [← Finset.mul_sum,Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  have hd' : d≤k := by have h:=Finset.mem_range.mp hd;omega
  rw [←Finset.mul_sum,character_fusion ha hc hd']
  simp only [weight,List.map_cons,List.prod_cons]
  ring

/-- Every external charge c, not only c=0. These intermediate channels
are necessary when neighboring puncture patches are glued. -/
theorem arbitrary_charge (k : ℕ) (as : List ℕ) (c : ℕ)
    (ha : ∀a∈as,a≤k) (hc : c≤k) : (blocks k as c:ℝ)=spectral k as c := by
  induction as generalizing c with
  | nil =>
    simp only [blocks,spectral,weight,List.map_nil,List.prod_nil,mul_one]
    rw [sine_vacuum_orthogonal k c hc]
    split <;> norm_num
  | cons a as ih =>
    have ha' : a≤k := ha a (by simp)
    have hrs : ∀s∈as,s≤k := fun s hs=>ha s (List.mem_cons_of_mem a hs)
    rw [blocks,Nat.cast_sum,←step ha' hc as]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    exact ih _ hrs (output_valid ha' hc (by omega))

/-- Arbitrary puncture content on the two-sphere, normalized positive vacuum
measure times the product of the finite-k characters. -/
theorem arbitrary_spin_verlinde (k : ℕ) (as : List ℕ) (ha : ∀a∈as,a≤k) :
    (blocks k as 0:ℝ)=2/((k:ℝ)+2) * ∑d ∈ Finset.range (k+1),
      (Real.sin (phase k (d+1)))^2*(as.map (character k d)).prod := by
  rw [arbitrary_charge k as 0 ha (Nat.zero_le _)]
  unfold spectral
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [weight,mode,Nat.cast_zero,zero_add,one_mul];ring

/-- Different orderings yield isomorphic fusion-channel counts. The
physical labels are still held fixed, not divided by a factorial. -/
theorem reorder (k : ℕ) {as bs : List ℕ} (hp : as.Perm bs) (c : ℕ)
    (ha : ∀a∈as,a≤k) (hc : c≤k) : blocks k as c=blocks k bs c := by
  have hb : ∀a∈bs,a≤k := fun a h=>ha a (hp.mem_iff.mpr h)
  apply Nat.cast_injective (R:=ℝ)
  rw [arbitrary_charge k as c ha hc,arbitrary_charge k bs c hb hc]
  unfold spectral weight
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [(hp.map (character k j)).prod_eq]

end
end LQG.Phenomenology.Horizon.AllSpin

#print axioms LQG.Phenomenology.Horizon.AllSpin.arbitrary_spin_verlinde
