import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Original positive v=4n homogeneous geometry: exact reduced
edge-current Green solution with the endpoint chi_0=0. This is the
actual inverse-threshold kernel and finite-source tail of the normalized
massive MS coefficient, not a model inverse with a regulator. -/
namespace LQG.Phenomenology.HybridMSOriginalGreenRepair
open scoped BigOperators
set_option maxHeartbeats 400000

/-- Actual regular zero-energy odd harmonic resistance. -/
noncomputable def resistance (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, 1/(2*(k:ℝ)+1)
theorem resistance_succ (n : ℕ) :
    resistance (n+1) = resistance n+1/(2*(n:ℝ)+1) :=
  Finset.sum_range_succ _ _
lemma resistance_nonneg (n : ℕ) : 0 ≤ resistance n :=
  Finset.sum_nonneg (fun _ _ => by positivity)
lemma resistance_zero : resistance 0 = 0 := by simp [resistance]

/-- Actual edge resistance has the required logarithmic bounds. -/
theorem resistance_log_bounds (n : ℕ) :
    (1/2:ℝ)*Real.log ((n:ℝ)+1) ≤ resistance n ∧
      resistance n ≤ 1+Real.log (n:ℝ) := by
  have hH : (harmonic n : ℝ) = ∑ k ∈ Finset.range n, 1/((k:ℝ)+1) := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add, Nat.cast_one, Rat.cast_add, Rat.cast_one, one_div]
  have hlow : (1/2:ℝ)*(harmonic n : ℝ) ≤ resistance n := by
    rw [hH,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hk0 : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
    have hp : 0 < (k:ℝ)+1 := by linarith
    have hp2 : 0 < 2*(k:ℝ)+1 := by linarith
    field_simp [hp.ne',hp2.ne']
    <;> nlinarith
  have hup : resistance n ≤ (harmonic n : ℝ) := by
    rw [hH]
    apply Finset.sum_le_sum
    intro k hk
    exact one_div_le_one_div_of_le (by positivity) (by linarith [show (0:ℝ)≤(k:ℝ) by positivity])
  have hl : Real.log ((n:ℝ)+1) ≤ (harmonic n:ℝ) := by
    simpa only [Nat.cast_add,Nat.cast_one] using (log_add_one_le_harmonic n)
  exact ⟨(mul_le_mul_of_nonneg_left hl (by norm_num : 0 ≤ (1/2:ℝ))).trans hlow,
    hup.trans (harmonic_le_one_add_log n)⟩

/-- The actual positive geometry Green reduced column. Physical output
at n is this coefficient divided by sqrt n. -/
noncomputable def reducedGreen (c : ℝ) (m n : ℕ) : ℝ :=
  2*resistance (min n m)/(c*Real.sqrt (m:ℝ))
noncomputable def physicalGreen (c : ℝ) (m n : ℕ) : ℝ :=
  reducedGreen c m n / Real.sqrt (n:ℝ)

/-- The original edge weight is n+1/2 on the actual semilattice. -/
noncomputable def edgeFlux (c : ℝ) (χ : ℕ → ℝ) (n : ℕ) : ℝ :=
  c*((n:ℝ)+1/2)*(χ (n+1)-χ n)
noncomputable def reducedQ (c : ℝ) (χ : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (n:ℝ)*(edgeFlux c χ (n-1)-edgeFlux c χ n)

/-- The exact inverse current is constant below the source and vanishes
after it, so its jump is the original unit source. -/
theorem green_edge_flux (c : ℝ) (m n : ℕ) (hc : 0 < c) (hm : 0 < m) :
    edgeFlux c (reducedGreen c m) n = if n<m then 1/Real.sqrt (m:ℝ) else 0 := by
  have hr : 0 < Real.sqrt (m:ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.mpr hm)
  by_cases h : n<m
  · rw [if_pos h]
    unfold edgeFlux reducedGreen
    rw [min_eq_left h.le, min_eq_left (Nat.succ_le_of_lt h),resistance_succ]
    have hp : 0 < 2*(n:ℝ)+1 := by positivity
    field_simp [hc.ne',hr.ne',hp.ne']
    <;> ring
  · rw [if_neg h]
    have hle := Nat.le_of_not_gt h
    unfold edgeFlux reducedGreen
    rw [min_eq_right hle,min_eq_right (hle.trans (Nat.le_succ _)),sub_self,mul_zero]

theorem original_green_source_row (c : ℝ) (m n : ℕ)
    (hc : 0 < c) (hm : 0 < m) (hn : 0 < n) :
    reducedQ c (reducedGreen c m) n = if n=m then 1 else 0 := by
  unfold reducedQ
  rw [green_edge_flux c m (n-1) hc hm,green_edge_flux c m n hc hm]
  by_cases h : n=m
  · subst n
    rw [if_pos rfl, if_pos (by omega : m-1<m), if_neg (by omega : ¬m<m), sub_zero]
    have hp : 0 < Real.sqrt (m:ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.mpr hm)
    field_simp [hp.ne']
  · rw [if_neg h]
    by_cases h' : n<m
    · rw [if_pos h',if_pos (by omega : n-1<m),sub_self,mul_zero]
    · rw [if_neg h', if_neg (by omega : ¬n-1<m), sub_self,mul_zero]

/-- Original physical geometry row J0 c, with the actual square-root
volume weights (not a constant-coefficient Laplacian). -/
noncomputable def originalQ (c : ℝ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  c*(2*(n:ℝ)^2*f n
    - ((n:ℝ)+1/2)*Real.sqrt ((n:ℝ)*((n:ℝ)+1))*f (n+1)
    - ((n:ℝ)-1/2)*Real.sqrt ((n:ℝ)*((n:ℝ)-1))*f (n-1))

/-- The source edge-flux row is precisely the physical Q row under the
actual chi_n=sqrt n f_n substitution, including n=1 lower endpoint. -/
theorem physical_reduced_row (c : ℝ) (χ : ℕ → ℝ) (n : ℕ) (hn : 0 < n)
    (hzero : χ 0=0) :
    originalQ c (fun k => χ k/Real.sqrt (k:ℝ)) n = reducedQ c χ n := by
  have hnreal : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hs : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 hnreal
  have hnm : ((n-1:ℕ):ℝ)=(n:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have hnp : ((n+1:ℕ):ℝ)=(n:ℝ)+1 := by simp
  have hp : 0 < Real.sqrt ((n:ℝ)+1) := Real.sqrt_pos.2 (by positivity)
  have hleft : Real.sqrt ((n-1:ℕ):ℝ)*(χ (n-1)/Real.sqrt ((n-1:ℕ):ℝ))=χ (n-1) := by
    by_cases h : n-1=0
    · simp [h,hzero]
    · have hl : 0 < Real.sqrt ((n-1:ℕ):ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))
      field_simp [hl.ne']
  have hmain : (n:ℝ)^2*(χ n/Real.sqrt (n:ℝ)) = (n:ℝ)*Real.sqrt (n:ℝ)*χ n := by
    calc
      (n:ℝ)^2*(χ n/Real.sqrt (n:ℝ)) =
          (n:ℝ)*(Real.sqrt (n:ℝ)*Real.sqrt (n:ℝ))*(χ n/Real.sqrt (n:ℝ)) := by
            rw [Real.mul_self_sqrt hnreal.le]; ring
      _ = _ := by field_simp [hs.ne'] <;> ring
  have hright : Real.sqrt ((n:ℝ)+1)*(χ (n+1)/Real.sqrt ((n:ℝ)+1))=χ (n+1) := by
    field_simp [hp.ne']
  dsimp only [originalQ,reducedQ,edgeFlux]
  rw [Real.sqrt_mul hnreal.le,Real.sqrt_mul hnreal.le, hnp, ← hnm]
  -- Pay the exact square roots on the two neighbors and the center.
  calc
    _ = c*(2*((n:ℝ)^2*(χ n/Real.sqrt (n:ℝ)))
      - ((n:ℝ)+1/2)*Real.sqrt (n:ℝ)*(Real.sqrt ((n:ℝ)+1)*(χ (n+1)/Real.sqrt ((n:ℝ)+1)))
      - ((n:ℝ)-1/2)*Real.sqrt (n:ℝ)*(Real.sqrt ((n-1:ℕ):ℝ)*(χ (n-1)/Real.sqrt ((n-1:ℕ):ℝ)))) := by ring
    _ = _ := by
      rw [hmain,hright,hleft,hnm]
      have hidx : n-1+1=n := by omega
      rw [hidx]
      ring

theorem original_physical_green_source (c : ℝ) (m n : ℕ)
    (hc : 0 < c) (hm : 0 < m) (hn : 0 < n) :
    originalQ c (physicalGreen c m) n = if n=m then 1 else 0 := by
  change originalQ c (fun k => reducedGreen c m k/Real.sqrt (k:ℝ)) n = _
  rw [physical_reduced_row c _ n hn (by simp [reducedGreen,resistance_zero])]
  exact original_green_source_row c m n hc hm hn

/-- Finite actual source and its threshold charge. No missing row or
finite-matrix inverse approximation is made. -/
noncomputable def charge (N : ℕ) (y : ℕ → ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 N, resistance m /Real.sqrt (m:ℝ)*y m
noncomputable def response (c : ℝ) (N : ℕ) (y : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 N, y m*physicalGreen c m n

/-- The exact original inverse Green response beyond the finite source
support is the threshold charge divided by sqrt n, including its
coefficient 2/c. -/
theorem exact_green_tail (c : ℝ) (N : ℕ) (y : ℕ → ℝ) (n : ℕ)
    (hc : 0 < c) (hn : N < n) : response c N y n = (2/c)*charge N y/Real.sqrt (n:ℝ) := by
  unfold response charge
  rw [Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m hm
  have hmn : m≤n := ((Finset.mem_Icc.mp hm).2).trans hn.le
  unfold physicalGreen reducedGreen
  rw [min_eq_right hmn]
  have hm0 : 0 < Real.sqrt (m:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (Finset.mem_Icc.mp hm).1)
  have hn0 : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.mpr (by omega))
  field_simp [hc.ne',hm0.ne',hn0.ne'] <;> ring

/-- Nonzero threshold charge produces an actual nonsquare-summable tail;
zero threshold charge produces a finite (therefore square-summable) output.
This is the inverse Green domain statement, not merely a norm heuristic. -/
theorem original_green_threshold_iff (c : ℝ) (N : ℕ) (y : ℕ → ℝ) (hc : 0<c) :
    Summable (fun n : ℕ => (response c N y n)^2) ↔ charge N y=0 := by
  constructor
  · intro hs
    by_contra hq
    let A := (2/c)*charge N y
    have hA : A≠0 := mul_ne_zero (by positivity) hq
    have hshift : Summable (fun k : ℕ => (response c N y (k+(N+1)))^2) :=
      (summable_nat_add_iff (N+1)).mpr hs
    have he : ∀ k : ℕ, (response c N y (k+(N+1)))^2 =
        A^2*((((k+(N+1):ℕ):ℝ)))⁻¹ := by
      intro k
      rw [exact_green_tail c N y _ hc (by omega),div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
      dsimp [A]
      rw [div_eq_mul_inv]
    have hm := hshift.congr he
    have hi := hm.mul_left (1/A^2)
    have hh : Summable (fun k : ℕ => (((k+(N+1):ℕ):ℝ))⁻¹) := by
      apply hi.congr
      intro k
      field_simp [hA]
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff (N+1)).mp hh)
  · intro hz
    apply summable_of_ne_finset_zero (s := Finset.range (N+1))
    intro n hn
    have h : N<n := by simpa [Finset.mem_range] using hn
    rw [exact_green_tail c N y n hc h,hz,mul_zero,zero_div,zero_pow (by decide : (2:ℕ)≠0)]

#print axioms resistance_log_bounds
#print axioms original_green_source_row
#print axioms physical_reduced_row
#print axioms original_physical_green_source
#print axioms exact_green_tail
#print axioms original_green_threshold_iff
end LQG.Phenomenology.HybridMSOriginalGreenRepair
