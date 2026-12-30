import LQG.Phenomenology.BianchiCausalRay

/-! # Constants of geodesic motion and the strict Kasner range
The diagonal Bianchi I translation charges Kᵢ give
dt/dλ=√(m²+Σ Kᵢ²/aᵢ²), dxᵢ/dλ=Kᵢ/aᵢ².
We check the spatial Killing conservation, causal normalization and the
affine time acceleration from the metric rates. Distinct from conclusions
drawn merely from bounded Hubble rates. Singh 1112.6391 §IV.A. -/
namespace LQG.Phenomenology.AxisOptics
open LQG.Phenomenology.FlatFLRW LQG.Phenomenology.Thiemann LQG.Phenomenology.HamiltonFlow
open LQG.Phenomenology.CanonicalLife LQG.Phenomenology.StiffCharge Real Set Filter Finset
open scoped Topology BigOperators
noncomputable section

def flightSq (m:ℝ)(k:Fin 3→ℝ)(f:Fin 3→ℝ→ℝ)(t:ℝ):ℝ:=m^2+∑i,(k i*inverseScale (f i) t)^2
def flight (m:ℝ)(k:Fin 3→ℝ)(f:Fin 3→ℝ→ℝ)(t:ℝ):ℝ:=sqrt (flightSq m k f t)
def spatialVelocity (k:Fin 3→ℝ)(f:Fin 3→ℝ→ℝ)(i:Fin 3)(t:ℝ):ℝ:=k i*(inverseScale (f i) t)^2
def forceTerm (k:Fin 3→ℝ)(f F:Fin 3→ℝ→ℝ)(t:ℝ):ℝ:=∑i,F i t*(k i*inverseScale (f i) t)^2
def active (m:ℝ)(k:Fin 3→ℝ):Prop:=m≠0 ∨ ∃i,k i≠0

theorem flight_sq_positive {m:ℝ}{k:Fin 3→ℝ}(hz:active m k)(f:Fin 3→ℝ→ℝ)(t:ℝ):
    0<flightSq m k f t:=by
  unfold flightSq;rcases hz with hm|⟨i,hi⟩
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hm) (sum_nonneg fun j _=>sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sum_pos' (fun j _=>sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero (mul_ne_zero hi (exp_pos _).ne')⟩)

theorem killing_integral (k:Fin 3→ℝ)(f:Fin 3→ℝ→ℝ)(i:Fin 3)(t:ℝ):
    (rexp (f i t))^2*spatialVelocity k f i t=k i:=by
  unfold spatialVelocity inverseScale;rw [Real.exp_neg,inv_pow];field_simp [(exp_pos _).ne']

theorem causal_shell (m:ℝ)(k:Fin 3→ℝ)(f:Fin 3→ℝ→ℝ)(t:ℝ):
    -(flight m k f t)^2+∑i,(rexp (f i t)*spatialVelocity k f i t)^2= -m^2:=by
  have h(i:Fin 3):rexp (f i t)*spatialVelocity k f i t=k i*inverseScale (f i) t:=by
    unfold spatialVelocity inverseScale;rw [Real.exp_neg];field_simp [(exp_pos _).ne']
  unfold flight;rw [sq_sqrt (show 0≤flightSq m k f t by unfold flightSq;positivity)]
  simp_rw [h];unfold flightSq;ring

theorem temporal_force {m:ℝ}{k:Fin 3→ℝ}(hz:active m k)(f F:Fin 3→ℝ→ℝ)
    (df:∀i t,HasDerivAt (f i) (F i t) t)(t:ℝ):
    HasDerivAt (flight m k f) (-forceTerm k f F t/flight m k f t) t:=by
  have dh (i:Fin 3):HasDerivAt (fun r=>(k i*inverseScale (f i) r)^2)
      (-(2*F i t)*(k i*inverseScale (f i) t)^2) t:=by
    convert! ((inv_deriv (df i) t).const_mul (k i)).pow 2 using 1
    ring
  have hs:=((HasDerivAt.fun_sum (u:=univ) (fun i _=>dh i)).const_add (m^2)).sqrt (flight_sq_positive hz f t).ne'
  convert! hs using 1;unfold flight forceTerm flightSq
  rw [show (∑i,-(2*F i t)*(k i*inverseScale (f i) t)^2)= -2*∑i,F i t*(k i*inverseScale (f i) t)^2 by rw [mul_sum];apply sum_congr rfl;intro i _;ring]
  ring

theorem kasner_range (M:Model){p:ℝ}(hp:p≠0)(Z:Vec)(i:Fin 3):-1/3<kasnerIndex M p Z i ∧ kasnerIndex M p Z i<1:=by
  let r:=kasnerIndex M p Z;let w:=8*π*M.G*(scalarIndex M p Z)^2
  have hx:scalarIndex M p Z≠0:=div_ne_zero (neg_ne_zero.mpr hp) (speed_pos M hp Z).ne'
  have hw:0<w:=by unfold w;positivity [M.G_pos,pi_pos,sq_pos_of_ne_zero hx]
  have hc:=kasner_constraint M hp Z
  have algebra (a b c:ℝ)(hu:a+b+c=1)(hs:a^2+b^2+c^2+w=1):-1/3<a ∧ a<1:=by
    have hh: (3*a+1)*(a-1)<0:=by nlinarith [sq_nonneg (b-c),show (b+c)^2=(1-a)^2 by rw [show b+c=1-a by linarith]]
    rcases (mul_neg_iff.mp hh) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> constructor <;> linarith
  rcases hc with ⟨h₁,h₂⟩;change r 0+r 1+r 2=1 at h₁;change r 0^2+r 1^2+r 2^2+w=1 at h₂
  change -1/3<r i ∧ r i<1
  fin_cases i
  · exact algebra _ _ _ h₁ h₂
  · exact algebra (r 1) (r 0) (r 2) (by linarith) (by linarith)
  · exact algebra (r 2) (r 0) (r 1) (by linarith) (by linarith)

end
end LQG.Phenomenology.AxisOptics
#print axioms LQG.Phenomenology.AxisOptics.temporal_force
#print axioms LQG.Phenomenology.AxisOptics.kasner_range
