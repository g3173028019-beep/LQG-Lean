import LQG.Phenomenology.HybridMSOriginalNeutralRepair
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Original normalized massive MS geometry graph: the actual edge-energy
rows and compact inverse source estimate from the published inverse-volume
factor. No spectral cutoff or replacement inverse is used. -/
namespace LQG.Phenomenology.HybridMSOriginalEnergyRepair
open HybridMSOriginalNeutralRepair (Y Y_bounds)
open scoped BigOperators ENNReal
local instance : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
set_option maxHeartbeats 400000

abbrev Geo := lp (fun _ : ℕ => ℂ) 2

noncomputable def chi (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  (Real.sqrt (n:ℝ) : ℂ)*f n
noncomputable def grad (c : ℝ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  (Real.sqrt (c*((n:ℝ)+1/2)) : ℂ)*(chi f (n+1)-chi f n)
noncomputable def moment (f : ℕ → ℂ) (n : ℕ) : ℝ :=
  (n:ℝ)^2*‖f n‖^2

lemma chi_sq (f : ℕ → ℂ) (n : ℕ) : ‖chi f n‖^2=(n:ℝ)*‖f n‖^2 := by
  rw [chi,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,
    sq_abs,Real.sq_sqrt (Nat.cast_nonneg n)]
lemma grad_sq (c : ℝ) (f : ℕ → ℂ) (n : ℕ) (hc : 0≤c) :
    ‖grad c f n‖^2=c*((n:ℝ)+1/2)*‖chi f (n+1)-chi f n‖^2 := by
  rw [grad,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,
    sq_abs,Real.sq_sqrt (by positivity)]
lemma norm_sub_sq (x y : ℂ) : ‖x-y‖^2≤2*(‖x‖^2+‖y‖^2) := by
  have h := pow_le_pow_left₀ (norm_nonneg (x-y)) (norm_sub_le x y) 2
  nlinarith [sq_nonneg (‖x‖-‖y‖)]

/-- The actual original Q energy is bounded by the true volume moment.
The separate coefficient 3 for the left endpoint and 2 for the right
endpoint account for the exact n+1/2 source weight. -/
theorem actual_edge_point_bound (c : ℝ) (f : ℕ → ℂ) (n : ℕ) (hc : 0≤c) :
    ‖grad c f n‖^2 ≤ 2*c*moment f (n+1)+3*c*moment f n := by
  rw [grad_sq c f n hc]
  calc
    _ ≤ c*((n:ℝ)+1/2)*(2*(‖chi f (n+1)‖^2+‖chi f n‖^2)) :=
      mul_le_mul_of_nonneg_left (norm_sub_sq _ _) (by positivity)
    _ = (2*c*((n:ℝ)+1/2)*((n:ℝ)+1))*‖f (n+1)‖^2+
        (2*c*((n:ℝ)+1/2)*(n:ℝ))*‖f n‖^2 := by
      rw [chi_sq,chi_sq,Nat.cast_add,Nat.cast_one]; ring
    _ ≤ _ := by
      unfold moment
      rw [Nat.cast_add,Nat.cast_one]
      have hn0 : 0≤(n:ℝ) := Nat.cast_nonneg _
      have ht : 2*c*((n:ℝ)+1/2)*((n:ℝ)+1)≤2*c*((n:ℝ)+1)^2 := by
        calc
          _ ≤ 2*c*((n:ℝ)+1)*((n:ℝ)+1) := by gcongr <;> linarith
          _ = _ := by ring
      have hs : 2*c*((n:ℝ)+1/2)*(n:ℝ)≤3*c*(n:ℝ)^2 := by
        by_cases hn : n=0
        · simp [hn]
        · have h1 : 1≤(n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
          calc
            _ = c*(n:ℝ)*(2*(n:ℝ)+1) := by ring
            _ ≤ c*(n:ℝ)*(3*(n:ℝ)) := by gcongr <;> linarith
            _ = _ := by ring
      simpa only [mul_assoc] using add_le_add
        (mul_le_mul_of_nonneg_right ht (sq_nonneg ‖f (n+1)‖))
        (mul_le_mul_of_nonneg_right hs (sq_nonneg ‖f n‖))

/-- Original half-line gradient belongs to ℓ² for the actual V graph.
This is the full infinite energy sum, not just finitely many rows. -/
theorem actual_energy_graph (c : ℝ) (f : ℕ → ℂ) (hc : 0≤c)
    (hf : Summable (moment f)) :
    Summable (fun n => ‖grad c f n‖^2) ∧
      (∑' n, ‖grad c f n‖^2)≤5*c*(∑' n, moment f n) := by
  have hshift : Summable (fun n => moment f (n+1)) := (summable_nat_add_iff 1).mpr hf
  have hdom := (hshift.mul_left (2*c)).add (hf.mul_left (3*c))
  have hs := hdom.of_nonneg_of_le (fun n => sq_nonneg _) (actual_edge_point_bound c f · hc)
  refine ⟨hs,(hs.tsum_le_tsum (actual_edge_point_bound c f · hc) hdom).trans ?_⟩
  rw [Summable.tsum_add (hshift.mul_left (2*c)) (hf.mul_left (3*c)),
    tsum_mul_left,tsum_mul_left]
  have hshiftSum : (∑' n, moment f (n+1)) = ∑' n, moment f n := by
    rw [hf.tsum_eq_zero_add]
    simp [moment]
  rw [hshiftSum]
  ring_nf <;> exact le_rfl

noncomputable def scaledTail (D : ℝ) (N : ℕ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n≤N then 0 else ((Y D n)⁻¹:ℝ) • f n

/-- The exact true Y denominator pays the original V moment with a
uniform shrinking tail. All n-dependent powers come from Y_bounds. -/
theorem source_tail_moment (D : ℝ) (N : ℕ) (f : ℕ → ℂ)
    (hD : 0<D) (n : ℕ) :
    moment (scaledTail D N f) n ≤
      (12/D)^2*((N:ℝ)+1)^(-2/3:ℝ)*‖f n‖^2 := by
  by_cases hn : n≤N
  · simp [moment,scaledTail,hn] <;> positivity
  have hn0 : 0<(n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (N:ℝ)+1≤(n:ℝ) := by exact_mod_cast (show N+1≤n by omega)
  have hp := Real.rpow_pos_of_pos hn0 (4/3:ℝ)
  have hY := (Y_bounds D n hD (by omega)).1
  have hY0 : 0<Y D n := (by positivity : 0<(D/12)*(n:ℝ)^(4/3:ℝ)).trans_le hY
  have hi : (Y D n)⁻¹ ≤ ((D/12)*(n:ℝ)^(4/3:ℝ))⁻¹ :=
    (inv_le_inv₀ hY0 (by positivity)).2 hY
  have hfactor : (n:ℝ)^2*((Y D n)⁻¹)^2≤(12/D)^2*(n:ℝ)^(-2/3:ℝ) := by
    calc
      _ ≤ (n:ℝ)^2*(((D/12)*(n:ℝ)^(4/3:ℝ))⁻¹)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hY0.le) hi 2) (sq_nonneg _)
      _ = (12/D)^2*(n:ℝ)^(-2/3:ℝ) := by
        have hpow : (n:ℝ)^2*(n:ℝ)^(-8/3:ℝ)=(n:ℝ)^(-2/3:ℝ) := by
          rw [← Real.rpow_natCast (n:ℝ) 2, ← Real.rpow_add hn0]
          congr 1 <;> norm_num
        rw [mul_inv_rev, mul_pow, ← Real.rpow_neg hn0.le,
          ← Real.rpow_mul_natCast hn0.le, show (-(4/3:ℝ))*((2:ℕ):ℝ)= -8/3 by norm_num,
          show ((D/12)⁻¹:ℝ)=12/D by ring, ← mul_assoc, hpow]
        ring
  have hdec : (n:ℝ)^(-2/3:ℝ)≤((N:ℝ)+1)^(-2/3:ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hn1 (by norm_num)
  unfold moment scaledTail
  rw [if_neg hn,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hfactor.trans
    (mul_le_mul_of_nonneg_left hdec (sq_nonneg _))) (sq_nonneg _)

/-- The compact inverse source estimate used for the true K* map, as an
infinite Hilbert energy bound on the exact volume-cut source. -/
theorem actual_compact_inverse_source_tail (c D : ℝ) (N : ℕ) (f : ℕ → ℂ)
    (hc : 0≤c) (hD : 0<D) (hf : Summable (fun n => ‖f n‖^2)) :
    Summable (fun n => ‖grad c (scaledTail D N f) n‖^2) ∧
      (∑' n, ‖grad c (scaledTail D N f) n‖^2) ≤
      (5*c*(12/D)^2*((N:ℝ)+1)^(-2/3:ℝ))*(∑' n, ‖f n‖^2) := by
  let C := (12/D)^2*((N:ℝ)+1)^(-2/3:ℝ)
  have hd := hf.mul_left C
  have hs := hd.of_nonneg_of_le (fun n => by unfold moment; positivity)
    (source_tail_moment D N f hD)
  obtain ⟨hg,hbound⟩ := actual_energy_graph c (scaledTail D N f) hc hs
  refine ⟨hg, hbound.trans ?_⟩
  calc
    _ ≤ 5*c*(∑' n, C*‖f n‖^2) :=
      mul_le_mul_of_nonneg_left (hs.tsum_le_tsum (source_tail_moment D N f hD) hd) (by positivity)
    _ = _ := by rw [tsum_mul_left]; unfold C; ring

#print axioms actual_edge_point_bound
#print axioms actual_energy_graph
#print axioms source_tail_moment
#print axioms actual_compact_inverse_source_tail
end LQG.Phenomenology.HybridMSOriginalEnergyRepair
