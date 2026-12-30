import LQG.SpinFoam.RepairMiddleColorCount
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Source-side actual harmonic color estimate from
all-color-green-frame-pressure.md, Eq. (3). Every true admissible
outgoing color in the given bin is summed with its original dimension
difference denominator. The magnetic HS envelope is the actual
previously proved compressed principal-series carrier, not a scalar
replacement of a CG row. -/
namespace LQG.SpinFoam.Edge
open Finset
open LQG.SpinFoam.Magnetic
noncomputable section
set_option maxHeartbeats 250000

def actualSourceColors (m r s : ℕ) (bin : Finset ℕ) : Finset ℕ := by
  classical
  exact bin.filter (fun n=>fourAdmissible m n r s)

lemma actualSourceColors_polygon (m r s : ℕ) (bin : Finset ℕ) {n : ℕ}
    (hn : n∈actualSourceColors m r s bin) : n≤m+r+s := by
  classical
  unfold actualSourceColors at hn
  have h := (mem_filter.mp hn).2
  unfold fourAdmissible at h
  omega

def sourceDimensionGap (m n : ℕ) : ℕ :=
  (m+1-(n+1))+(n+1-(m+1))

noncomputable def sourceColorWeight (m n : ℕ) : ℝ :=
  1/(((sourceDimensionGap m n):ℝ)+1)

/-- The true color harmonic denominator is indexed by the difference
of the physical representation dimensions d_m=m+1 and d_n=n+1. -/
theorem actual_source_color_harmonic (m r s : ℕ) (bin : Finset ℕ) :
    (∑ n ∈ actualSourceColors m r s bin,sourceColorWeight m n) ≤
      2*(1+Real.log ((m+r+s+1:ℕ):ℝ)) := by
  let A := actualSourceColors m r s bin
  let D := m+r+s
  let low := A.filter (fun n=>n≤m)
  let high := A.filter (fun n=>¬n≤m)
  have hlow : (∑ n ∈ low,sourceColorWeight m n)≤
      ∑ k ∈ range (D+1),1/((k:ℝ)+1) := by
    apply Finset.sum_le_sum_of_injOn (fun n : ℕ=>m-n)
    · intro a ha b hb h
      have ha' := (mem_filter.mp ha).2
      have hb' := (mem_filter.mp hb).2
      change m-a=m-b at h
      omega
    · intro k hk
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
      apply mem_range.mpr
      dsimp [D]
      omega
    · intro n hn
      have hn' := (mem_filter.mp hn).2
      unfold sourceColorWeight
      rw [show sourceDimensionGap m n=m-n by unfold sourceDimensionGap;omega]
    · intro k _ _
      positivity
  have hhigh : (∑ n ∈ high,sourceColorWeight m n)≤
      ∑ k ∈ range (D+1),1/((k:ℝ)+1) := by
    apply Finset.sum_le_sum_of_injOn (fun n : ℕ=>n-m)
    · intro a ha b hb h
      have ha' := (mem_filter.mp ha).2
      have hb' := (mem_filter.mp hb).2
      change a-m=b-m at h
      omega
    · intro k hk
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
      have hn' : n∈A := (mem_filter.mp hn).1
      have hpoly := actualSourceColors_polygon m r s bin hn'
      apply mem_range.mpr
      dsimp [D]
      omega
    · intro n hn
      have hm : m≤n := le_of_lt (lt_of_not_ge (mem_filter.mp hn).2)
      unfold sourceColorWeight
      rw [show sourceDimensionGap m n=n-m by unfold sourceDimensionGap;omega]
    · intro k _ _
      positivity
  have hH : (∑ k ∈ range (D+1),1/((k:ℝ)+1))≤1+Real.log ((D+1:ℕ):ℝ) := by
    have he : (harmonic (D+1):ℝ) = ∑ k ∈ range (D+1),1/((k:ℝ)+1) := by
      simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,Nat.cast_add,Nat.cast_one,
        Rat.cast_add,Rat.cast_one,one_div]
    rw [←he]
    exact harmonic_le_one_add_log (D+1)
  change (∑ n ∈ A,sourceColorWeight m n)≤_
  rw [← Finset.sum_filter_add_sum_filter_not A (fun n=>n≤m)]
  change (∑ n ∈ low,sourceColorWeight m n)+(∑ n ∈ high,sourceColorWeight m n)≤
      2*(1+Real.log ((D+1:ℕ):ℝ))
  linarith

noncomputable def sourceSphericalWeight (ρ : ℝ) : ℝ :=
  (32*(1+Real.cosh 1))*phiRadial (2*ρ)*(1+if 2*ρ≤1 then 1/(2*ρ) else 0)

lemma sourceSphericalWeight_nonneg (ρ : ℝ) (hρ : 0<ρ) :
    0≤sourceSphericalWeight ρ := by
  unfold sourceSphericalWeight phiRadial
  have hs : 0<Real.sinh (2*ρ) := Real.sinh_pos_iff.mpr (by positivity)
  split <;> positivity

/-- Actual original all-output source-side magnetic sum in (3), with
the physical CG denominator and the actual restored Cartan HS
carrier. This is a sum over true bin-admissible colors, with no
factor proportional to the bin dimension or tag count. -/
theorem actual_source_color_HS_sum (γ ρ : ℝ) (hρ : 0<ρ)
    (m r s : ℕ) (bin : Finset ℕ) :
    (∑ n ∈ actualSourceColors m r s bin,
      sourceColorWeight m n*magneticHS γ ρ n^2) ≤
      2*(1+Real.log ((m+r+s+1:ℕ):ℝ))*(sourceSphericalWeight ρ)^2 := by
  have hHS : ∀ n,magneticHS γ ρ n^2≤(sourceSphericalWeight ρ)^2 := by
    intro n
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (actual_HS_spherical_envelope γ hρ n) 2
  have hsum := actual_source_color_harmonic m r s bin
  calc
    _ ≤ ∑ n ∈ actualSourceColors m r s bin,
        sourceColorWeight m n*(sourceSphericalWeight ρ)^2 :=
      sum_le_sum (fun n _=>mul_le_mul_of_nonneg_left (hHS n) (by unfold sourceColorWeight;positivity))
    _ = (∑ n ∈ actualSourceColors m r s bin,sourceColorWeight m n)*(sourceSphericalWeight ρ)^2 := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hsum (sq_nonneg _)

#print axioms actualSourceColors_polygon
#print axioms actual_source_color_harmonic
#print axioms actual_source_color_HS_sum
end
end LQG.SpinFoam.Edge
