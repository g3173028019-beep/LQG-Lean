import LQG.Phenomenology.RotatingHorizonTiltSusceptibility
import LQG.Phenomenology.HorizonCriticalLevelLimit

/-! # High-spin control before moving the Chern–Simons level
The real area cost grows at least linearly with spin. At the nonrotating
critical inverse area this supplies a uniform summable quadratic susceptibility
for all colours, even when the integrability wall diverges arbitrarily fast. -/
namespace LQG.Phenomenology.Horizon.AllSpin
open Real Finset Filter
open scoped BigOperators Topology
noncomputable section

def heatTerm (u β:ℝ)(i:ℕ):ℝ:=2*exp (β*u/2)*(((i:ℝ)+2)*((i:ℝ)+1)^2)*exp (-β*u/2)^i
def heatBudget (u β:ℝ):ℝ:=∑'i:ℕ,heatTerm u β i

theorem heat_nonnegative(u β:ℝ)(i:ℕ):0≤heatTerm u β i:=by unfold heatTerm;positivity

theorem heat_summable {u β:ℝ}(hu:0<u)(hb:0<β):Summable (heatTerm u β):=by
  let r:=exp (-β*u/2);have hr:‖r‖<1:=by unfold r;rw [Real.norm_of_nonneg (exp_pos _).le,exp_lt_one_iff];nlinarith only [mul_pos hu hb]
  have h(j:ℕ):Summable (fun i:ℕ=>(i:ℝ)^j*r^i):=summable_pow_mul_geometric_of_norm_lt_one j hr
  have H:=(((((h 3).add ((h 2).mul_left 4)).add ((h 1).mul_left 5)).add ((h 0).mul_left 2)).mul_left (2*exp (β*u/2)))
  apply H.congr;intro i;unfold heatTerm r;ring

theorem tilted_boltzmann_control {u β η:ℝ}(hu:0<u)(hb:0<β)(hη:η≤β*u/2)(i:ℕ):
    boltzmann u β (i+1)*exp (η*((i:ℝ)+1))≤exp (β*u/2)*exp (-β*u/2)^i:=by
  have H:=boltzmann_bound hu hb i
  have E:=exp_le_exp.mpr (mul_le_mul_of_nonneg_right hη (by positivity : 0≤(i:ℝ)+1))
  calc _≤exp (-β*u)^i*exp (β*u/2*((i:ℝ)+1)):=mul_le_mul H E (exp_pos _).le (by positivity)
       _=_:=by rw [←exp_natCast_mul,←exp_natCast_mul,←exp_add,←exp_add];congr 1;ring

theorem damped_character {u β η:ℝ}(hu:0<u)(hb:0<β)(η0:0≤η)(η1:η≤β*u/2)(i:ℕ):
    boltzmann u β (i+1)*tiltCharacter η (i+1)≤classicalTerm u β i+η^2*heatTerm u β i:=by
  let b:=boltzmann u β (i+1);have bp:0<b:=exp_pos _
  have H:=mul_le_mul_of_nonneg_left (character_quadratic η0 (i+1)) bp.le
  have G:=tilted_boltzmann_control hu hb η1 i
  push_cast at H
  have GG:=mul_le_mul_of_nonneg_left G (show 0≤2*η^2*((i:ℝ)+2)*((i:ℝ)+1)^2 by positivity)
  change b*tiltCharacter η (i+1)≤_;unfold classicalTerm heatTerm;change b*_≤b*(_+2)+_
  change b*exp (η*((i:ℝ)+1))≤_ at G
  change 2*η^2*((i:ℝ)+2)*((i:ℝ)+1)^2*(b*exp (η*((i:ℝ)+1)))≤_ at GG
  linarith only [H,GG]

end
end LQG.Phenomenology.Horizon.AllSpin
#print axioms LQG.Phenomenology.Horizon.AllSpin.damped_character
