import LQG.Phenomenology.RotatingHorizonAllColorTail
import LQG.Phenomenology.RotatingHorizonAllColorChernoff

/-! # A strict, level-uniform cold domain at prescribed angular velocity
At the nonrotating critical pressure, moving inverse area by dη costs linear
weight, whereas the magnetic pressure increases only quadratically. Thus for
any d>0 there is a *fixed*, strictly positive tilt below criticality for every
level, not an infinitesimal formal expansion with an unbounded remainder. -/
namespace LQG.Phenomenology.Horizon.AllSpin
open Real Finset
noncomputable section

theorem uniform_shifted_pressure {u β d η:ℝ}(hu:0<u)(hb:0<β)(hR:classicalPressure u β=1)
    (hd:0≤d)(η0:0≤η)(η1:η≤β*u/2)(k:ℕ):
    tiltPressure k u (β+d*η) η ≤ exp (-(d*η*u))*(1+η^2*heatBudget u β):=by
  let D:=exp (-(d*η*u));have hp:0≤D:=(exp_pos _).le
  have per(i:ℕ):boltzmann u (β+d*η) (i+1)*tiltCharacter η (i+1)≤D*(classicalTerm u β i+η^2*heatTerm u β i):=by
    have hn:0≤tiltCharacter η (i+1):=sum_nonneg (fun _ _=>(exp_pos _).le)
    have b:boltzmann u (β+d*η) (i+1)≤D*boltzmann u β (i+1):=by
      unfold boltzmann D;rw [←exp_add];apply exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left (area_lower hu i) (mul_nonneg hd η0)]
    calc _≤(D*boltzmann u β (i+1))*tiltCharacter η (i+1):=mul_le_mul_of_nonneg_right b hn
         _≤_:=by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (damped_character hu hb η0 η1 i) hp
  have p:∑i∈range k,classicalTerm u β i≤1:=by rw [←hR];exact (classic_summable hu hb).sum_le_tsum _ (fun i _=>(classic_pos _ _ _).le)
  have t:∑i∈range k,heatTerm u β i≤heatBudget u β:=(heat_summable hu hb).sum_le_tsum _ (fun _ _=>heat_nonnegative ..)
  change ∑i∈range k,_≤D*(1+η^2*heatBudget u β)
  calc _≤∑i∈range k,D*(classicalTerm u β i+η^2*heatTerm u β i):=sum_le_sum (fun i _=>per i)
       _≤_:=by rw [←mul_sum,sum_add_distrib,←mul_sum];exact mul_le_mul_of_nonneg_left (add_le_add p (mul_le_mul_of_nonneg_left t (sq_nonneg _))) hp

theorem positive_cold_tilt {u β d:ℝ}(hu:0<u)(hb:0<β)(hr:classicalPressure u β=1)(hd:0<d):
    ∃ η Q:ℝ,0<η ∧ Q<1 ∧ ∀k:ℕ,tiltPressure k u (β+d*η) η≤Q:=by
  let H:=heatBudget u β
  have hH:0≤H:=tsum_nonneg (heat_nonnegative u β)
  let η:=min (β*u/2) (d*u/(2*(H+1)))
  have hη:0<η:=lt_min (by positivity) (by positivity)
  have η1:η≤β*u/2:=min_le_left ..
  have h:η*(2*(H+1))≤d*u:=(le_div_iff₀ (by positivity)).mp (min_le_right _ _ : η≤d*u/(2*(H+1)))
  have h1:η*H<d*u:=by nlinarith only [h,hη,mul_nonneg hη.le hH]
  have h2:1+η^2*H<exp (d*η*u):=by apply lt_of_lt_of_le _ (add_one_le_exp _);nlinarith only [mul_lt_mul_of_pos_left h1 hη]
  refine ⟨η,exp (-(d*η*u))*(1+η^2*H),hη,?_,fun k=>uniform_shifted_pressure hu hb hr hd.le hη.le η1 k⟩
  rw [Real.exp_neg,inv_mul_lt_one₀ (exp_pos _)];exact h2

end
end LQG.Phenomenology.Horizon.AllSpin
#print axioms LQG.Phenomenology.Horizon.AllSpin.positive_cold_tilt
