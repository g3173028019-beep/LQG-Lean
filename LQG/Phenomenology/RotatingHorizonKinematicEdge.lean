import LQG.Phenomenology.RotatingHorizonMacroscopicBracket

/-! # Angular-capacity edge is not Kerr extremality
Every area-carrying puncture's cost exceeds u times its maximum doubled spin
by at least u/2. Large positive angular chemical tilt therefore controls the
remaining exponential count even right at c/A→1/u. No continuum spin or
formal saddle estimate is used. -/
namespace LQG.Phenomenology.Horizon.AllSpin
open Real Finset Filter
open scoped BigOperators Topology
noncomputable section

theorem spin_area_excess {u:ℝ}(hu:0<u)(a:ℕ)(ha:0<a):u*((a:ℝ)+1/2)≤colorArea u a:=by
  unfold colorArea;apply mul_le_mul_of_nonneg_left _ hu.le;apply le_sqrt_of_sq_le
  have h:(1:ℝ)≤a:=by exact_mod_cast Nat.succ_le.mpr ha
  nlinarith only [h]

private theorem tilt_weight_le {η:ℝ}(hη:0≤η)(a:ℕ):tiltCharacter η a≤((a:ℝ)+1)*exp (η*a):=by
  calc _≤∑_m∈range (a+1),exp (η*a):=by
         apply sum_le_sum;intro m _;apply exp_le_exp.mpr;apply mul_le_mul_of_nonneg_left _ hη;unfold magnetic;linarith [Nat.cast_nonneg m (α:=ℝ)]
       _=_:=by simp

theorem edge_pressure {u δ η:ℝ}(hu:0<u)(hδ:0<δ)(hη:0≤η)(k:ℕ):
    tiltPressure k u (δ+η/u) η≤exp (-η/2)*classicalPressure u δ:=by
  have per(i:ℕ):boltzmann u (δ+η/u) (i+1)*tiltCharacter η (i+1)≤exp (-η/2)*classicalTerm u δ i:=by
    have hs:=spin_area_excess hu (i+1) (by omega);push_cast at hs
    have H:boltzmann u (δ+η/u) (i+1)*exp (η*((i:ℝ)+1))≤exp (-η/2)*boltzmann u δ (i+1):=by
      unfold boltzmann;rw [←exp_add,←exp_add];apply exp_le_exp.mpr
      have hz:=mul_le_mul_of_nonneg_left hs hη
      field_simp [hu] <;> nlinarith only [hz]
    have K:=mul_le_mul_of_nonneg_left (tilt_weight_le hη (i+1)) (show 0≤boltzmann u (δ+η/u) (i+1) from (exp_pos _).le)
    push_cast at K;have F:=mul_le_mul_of_nonneg_right H (show 0≤(i:ℝ)+2 by positivity)
    unfold classicalTerm;linarith only [K,F]
  calc _≤∑i∈range k,exp (-η/2)*classicalTerm u δ i:=sum_le_sum (fun i _=>per i)
       _≤_:=by rw [←mul_sum];exact mul_le_mul_of_nonneg_left ((classic_summable hu hδ).sum_le_tsum _ (fun i _=>(classic_pos _ _ _).le)) (exp_pos _).le

theorem edge_estimate {u δ:ℝ}(hu:0<u)(hδ:0<δ):∃η:ℝ,0<η ∧ ∀(k:ℕ)(A:ℝ)(c:ℕ),0≤A→c≤k→
    (micro k u hu A c:ℝ)≤2*exp (δ*A+η*(A/u-c)):=by
  let P:=classicalPressure u δ;have p:0≤P:=tsum_nonneg (fun i=>(classic_pos u δ i).le)
  let η:=2*log (2*(1+P));have hη:0<η:=by unfold η;positivity [Real.log_pos (show 1<2*(1+P) by linarith)]
  have ez:exp (-η/2)=(2*(1+P))⁻¹:=by rw [show -η/2= -log (2*(1+P)) by unfold η;ring,Real.exp_neg,Real.exp_log (by positivity)]
  have p2:exp (-η/2)*P≤1/2:=by rw [ez,inv_mul_eq_div,div_le_div_iff₀ (by positivity) (by norm_num)];linarith
  refine ⟨η,hη,?_⟩;intro k A c hA hc
  have hh:=tilted_micro_bound hu (show 0≤δ+η/u by positivity) (by norm_num : (1/2:ℝ)<1) k ((edge_pressure hu hδ hη.le k).trans p2) A hA c hc
  rw [show (δ+η/u)*A-η*c=δ*A+η*(A/u-c) by ring,show ((1:ℝ)-1/2)⁻¹=2 by norm_num] at hh;exact hh

end
end LQG.Phenomenology.Horizon.AllSpin
#print axioms LQG.Phenomenology.Horizon.AllSpin.edge_estimate
