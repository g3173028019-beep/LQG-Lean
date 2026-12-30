import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Selecting a classical mean-phase branch before taking the limit
The exact sine Hamiltonian can be written as a quadratic in the scaled
mean phase X=VB, *with coefficients evaluated at the actual phases*.
Their limits are controlled even before a bound on X is established.
Selecting the negative root then proves a finite limit for X, rather
than expanding sin(B) under an unproved boundedness assumption.
-/
namespace LQG.Phenomenology.InfraredConstraint
open Real Filter
open scoped Topology
noncomputable section

theorem nonpositive_root {a b c x:ℝ} (ha:0<a) (hc:c<0) (hx:x≤0)
    (h:a*x^2+b*x+c=0) : x=(-b-sqrt (b^2-4*a*c))/(2*a):=by
  have hsq:(2*a*x+b)^2=b^2-4*a*c:=by linear_combination 4*a*h
  have hsgn:2*a*x+b≤0:=by
    by_contra! hp
    have hnon:=mul_nonpos_of_nonpos_of_nonneg hx hp.le
    nlinarith [mul_nonneg ha.le (sq_nonneg x)]
  rw [←hsq,sqrt_sq_eq_abs,abs_of_nonpos hsgn]
  field_simp [ha.ne'];ring

theorem negative_root_limit {ι:Type*} {l:Filter ι} {a b c x:ι→ℝ} {a₀ c₀:ℝ}
    (ha₀:0<a₀) (hc₀:c₀<0) (ha:Tendsto a l (𝓝 a₀)) (hb:Tendsto b l (𝓝 0))
    (hc:Tendsto c l (𝓝 c₀)) (hx:∀i,x i≤0) (h:∀i,a i*x i^2+b i*x i+c i=0) :
    Tendsto x l (𝓝 (-sqrt (-c₀/a₀))):=by
  have hs:=((hb.pow 2).sub ((ha.const_mul 4).mul hc)).sqrt
  have H:=(hb.neg.sub hs).div (ha.const_mul 2) (by positivity : 2*a₀≠0)
  have hR: (- (0:ℝ)-sqrt (0^2-4*a₀*c₀))/(2*a₀)= -sqrt (-c₀/a₀):=by
    have he: (0:ℝ)^2-4*a₀*c₀=(2*a₀)^2*(-c₀/a₀):=by field_simp [ha₀.ne'];ring
    rw [he,sqrt_mul (sq_nonneg _),sqrt_sq (by positivity : 0≤2*a₀)]
    field_simp [ha₀.ne'];ring
  rw [hR] at H
  apply H.congr'
  filter_upwards [ha.eventually_const_lt ha₀,hc.eventually_lt_const hc₀] with i hia hic
  exact (nonpositive_root hia hic (hx i) (h i)).symm

end
end LQG.Phenomenology.InfraredConstraint

#print axioms LQG.Phenomenology.InfraredConstraint.negative_root_limit
