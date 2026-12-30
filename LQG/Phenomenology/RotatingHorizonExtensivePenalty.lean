import LQG.Phenomenology.RotatingHorizonColdTilt
import LQG.Phenomenology.HorizonJointAreaLevel

/-! # Strict extensive entropy loss at macroscopic angular momentum, all colours
For real SU(2) levels and ordered distinguishable punctures with area cut A,
fix any positive doubled-angular-momentum to area density v. Even summing over
*every* admissible c=2J≥vA, the actual dimension is bounded by a strictly
smaller exponential rate than the stationary sector. The bound is uniform in
k; no fixed-spin punctures, large-k-before-A, or analytic continuation. -/
namespace LQG.Phenomenology.Horizon.AllSpin
open Real Finset Filter
open scoped BigOperators Topology
noncomputable section

def macroCount(k:ℕ)(u:ℝ)(hu:0<u)(v A:ℝ):ℕ:=∑c∈range (k+1),if v*A≤(c:ℝ) then micro k u hu A c else 0

theorem angular_pointwise_penalty {u β v:ℝ}(hu:0<u)(hb:0<β)(hr:classicalPressure u β=1)(hv:0<v):
    ∃ ε C τ:ℝ,0<ε ∧ 0<C ∧ 0<τ ∧ ∀ (k:ℕ)(A:ℝ)(c:ℕ),0≤A→c≤k→v*A≤(c:ℝ)→
      (micro k u hu A c:ℝ)≤C*exp ((β-ε)*A)*exp (-τ*c):=by
  obtain ⟨η,Q,hη,hQ,cold⟩:=positive_cold_tilt hu hb hr (show 0<v/4 by positivity)
  refine ⟨v*η/4,(1-Q)⁻¹,η/2,by positivity,inv_pos.mpr (sub_pos.mpr hQ),by positivity,?_⟩
  intro k A c hA hc hJ
  have h:=tilted_micro_bound hu (show 0≤β+v/4*η by positivity) hQ k (cold k) A hA c hc
  apply h.trans;rw [mul_assoc,←exp_add]
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (inv_nonneg.mpr (sub_nonneg.mpr hQ.le))
  linarith only [mul_le_mul_of_nonneg_left hJ hη.le]

theorem macroscopic_suppression {u β v:ℝ}(hu:0<u)(hb:0<β)(hr:classicalPressure u β=1)(hv:0<v):
    ∃ ε C:ℝ,0<ε ∧ 0<C ∧ ∀(k:ℕ)(A:ℝ),0≤A→(macroCount k u hu v A:ℝ)≤C*exp ((β-ε)*A):=by
  obtain ⟨ε,B,τ,hε,hB,hτ,pointwise⟩:=angular_pointwise_penalty hu hb hr hv
  let r:=exp (-τ);have hr0:0≤r:=(exp_pos _).le
  have hr1:r<1:=exp_lt_one_iff.mpr (neg_lt_zero.mpr hτ)
  refine ⟨ε,B*(1-r)⁻¹,hε,mul_pos hB (inv_pos.mpr (sub_pos.mpr hr1)),?_⟩
  intro k A hA
  have hsum:∑c∈range (k+1),r^c≤(1-r)⁻¹:=by
    rw [←tsum_geometric_of_lt_one hr0 hr1]
    exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun c _=>pow_nonneg hr0 c)
  unfold macroCount;push_cast
  calc _≤∑c∈range (k+1),(B*exp ((β-ε)*A))*r^c:=by
          apply sum_le_sum;intro c hc
          split_ifs with h
          · have hh:=pointwise k A c hA (by have:=mem_range.mp hc;omega) h
            dsimp only [r];rw [←exp_natCast_mul,mul_comm (c:ℝ) (-τ)];exact hh
          · positivity
       _≤_:=by
         rw [←mul_sum]
         calc _≤(B*exp ((β-ε)*A))*(1-r)⁻¹:=mul_le_mul_of_nonneg_left hsum (by positivity)
              _=_:=by ring

theorem individual_le_macro {k c:ℕ}{v A u:ℝ}(hu:0<u)(hc:c≤k)(hJ:v*A≤c):micro k u hu A c≤macroCount k u hu v A:=by
  unfold macroCount
  have hc':c∈range (k+1):=mem_range.mpr (by omega)
  have H:=single_le_sum (f:=fun c:ℕ=>if v*A≤(c:ℝ) then micro k u hu A c else 0) (fun _ _=>Nat.zero_le _) hc'
  simpa only [ite_eq_left hJ] using H

end
end LQG.Phenomenology.Horizon.AllSpin
#print axioms LQG.Phenomenology.Horizon.AllSpin.macroscopic_suppression
