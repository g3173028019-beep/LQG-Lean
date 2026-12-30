import LQG.Phenomenology.HorizonColoredPartition
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Finite-level entropy pressure from all spherical puncture sectors
For the area fugacity exp(−β A_j), the sum over every puncture number has
a finite Laplace transform exactly below unit Perron radius. We obtain
the resolvent including all finite-level fusion modes, not just the
leading channel or spin-half approximation. The divergence at the
endpoint is proved rather than inferred from numerical roots.
-/
namespace LQG.Phenomenology.Horizon.AllSpin
open LQG.Phenomenology.Horizon Filter Topology
open scoped BigOperators
noncomputable section

theorem vacuum_measure (k : ℕ) (w : ℕ→ℝ) (n : ℕ) :
    atSize k w n 0=∑d ∈ Finset.range (k+1),spectralMass k d*(eigenColor k w d)^n := by
  rw [colored_spectral _ _ _ _ (Nat.zero_le _),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  simp only [mode,spectralMass,Nat.cast_zero,zero_add,one_mul]
  ring

theorem positive_edge_lower (k : ℕ) (w : ℕ→ℝ) (n : ℕ) :
    spectralMass k 0*(eigenColor k w 0)^(2*n)≤atSize k w (2*n) 0 := by
  rw [vacuum_measure]
  exact Finset.single_le_sum (f:=fun d=>spectralMass k d*(eigenColor k w d)^(2*n))
    (fun d _=>mul_nonneg (mass_nonneg _ _) (by rw [←pow_abs_two_mul];positivity)) (by simp)

def resolvent (k : ℕ) (w : ℕ→ℝ) :=
  ∑d ∈ Finset.range (k+1),spectralMass k d*(1-eigenColor k w d)⁻¹

/-- Exact positive-real Laplace transform including nonleading modes. -/
theorem grand_sum (k : ℕ) {w : ℕ→ℝ} (hw : ∀j,0≤w j) (hr : eigenColor k w 0<1) :
    HasSum (fun n=>atSize k w n 0) (resolvent k w) := by
  have h (s : Finset ℕ) (hs : ∀d∈s,d≤k) :
      HasSum (fun n : ℕ=>∑d ∈ s,spectralMass k d*(eigenColor k w d)^n)
        (∑d ∈ s,spectralMass k d*(1-eigenColor k w d)⁻¹) := by
    induction s using Finset.induction with
    | empty => simp
    | @insert d s hd ih =>
      have h1:=((hasSum_geometric_of_abs_lt_one ((eigen_bound k hw (hs d (by simp))).trans_lt hr)).mul_left (spectralMass k d))
      have h2:=ih (fun i hi=>hs i (Finset.mem_insert_of_mem hi))
      simpa only [Finset.sum_insert hd] using h1.add h2
  apply (h (Finset.range (k+1)) (by intro d hd;have h:=Finset.mem_range.mp hd;omega)).congr_fun
  exact vacuum_measure k w

/-- The transform diverges *also at equality*. The top channel has
strictly positive vacuum projection; signs in odd modes cannot cancel it
out of the even-length subsequence. -/
theorem grand_converges_iff (k : ℕ) {w : ℕ→ℝ} (hw : ∀j,0≤w j) :
    Summable (fun n=>atSize k w n 0) ↔ eigenColor k w 0<1 := by
  refine ⟨?_,fun hr=>(grand_sum k hw hr).summable⟩
  intro hs
  by_contra! hr
  have he : Tendsto (fun n:ℕ=>2*n) atTop atTop :=
    tendsto_atTop.2 (fun m=>by filter_upwards [eventually_ge_atTop m] with i hi;omega)
  have ht:=hs.tendsto_atTop_zero.comp he
  have hh : spectralMass k 0≤0 := le_of_tendsto_of_tendsto' tendsto_const_nhds ht
    (fun n=>show spectralMass k 0≤atSize k w (2*n) 0 from calc
      _=spectralMass k 0*1 := by ring
      _≤spectralMass k 0*(eigenColor k w 0)^(2*n) :=
        mul_le_mul_of_nonneg_left (one_le_pow₀ hr) (mass_nonneg _ _)
      _≤_ := positive_edge_lower k w n)
  exact (extreme_weight_pos k).not_ge hh

/-- In physical units areaUnit = 4πγℓ_P². -/
theorem area_partition_criterion (k : ℕ) (areaUnit β : ℝ) :
    Summable (fun n=>atSize k (boltzmann areaUnit β) n 0) ↔
      (∑j ∈ Finset.range k, Real.exp (-β*colorArea areaUnit (j+1))*
        (mode k 0 (j+1)/Real.sin (phase k 1))) < 1 :=
  grand_converges_iff k (fun _=>(Real.exp_pos _).le)

end
end LQG.Phenomenology.Horizon.AllSpin

#print axioms LQG.Phenomenology.Horizon.AllSpin.grand_sum
#print axioms LQG.Phenomenology.Horizon.AllSpin.area_partition_criterion
