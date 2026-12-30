import Std

namespace LQG.Canonical.CubicDustRegularMassSpectrum

/-- The HLL nonzero ordinary, expanding b-branch is H=c a f(b).
The reduced vector cannot stop at a regular positive mass: along it
constancy enforces the true inverse relation a*f(b)=M/c. -/
theorem ordinaryBranch (c a f m : Rat) (hc : c≠0) (hf : f≠0)
    (hh : c*a*f=m) : a=m/(c*f) := by grind

/-- Time-window averaging gives h/T residual. Returning to one fixed
fundamental action h0 with R²h=h0 and physical energy E=RM yields
exactly a constant times 1/(E T). -/
theorem fixedPlanckBand (R h h0 m T : Rat) (hr : R≠0) (hm : m≠0)
    (ht : T≠0) (hs : R^2*h=h0) : R*h/T=h0*m/((R*m)*T) := by grind

/-- Configuration dimension after the regular Gauss quotient of a cubic
torus with v vertices and 3v oriented positive edges. The shell
transversal's real dimension is 2(d-1). -/
theorem sectionDimension (v : Int) :
    2*(3*(3*v)-3*v-1)=12*v-2 := by omega

/-- Exact second-moment spectral tail bound after inserting the
time-averaged packet instead of an ensemble assumption. -/
theorem tailBound (h T b err tail : Rat) (ht : 0<T) (hb : 0<b)
    (hm : 0<h) (hres : err≤h^2/T^2)
    (hs : (h*b)^2*tail≤err) : (T*b)^2*tail≤1 := by
  have hp : 0<T*T := Rat.mul_pos ht ht
  have hne : T^2≠0 := by
    have hx := Rat.ne_of_gt hp
    grind
  have hh :=
    Rat.mul_le_mul_of_nonneg_right (Rat.le_trans hs hres) (Rat.le_of_lt hp)
  have out : (h*h)*((T*b)^2*tail) ≤ (h*h)*1 := by
    calc
      _=((h*b)^2*tail)*(T*T) := by grind
      _≤(h^2/T^2)*(T*T) := hh
      _=h^2 := by
        rw [show T*T=T^2 by grind]
        exact Rat.div_mul_cancel hne
      _=_ := by grind
  exact Rat.le_of_mul_le_mul_left out (Rat.mul_pos hm hm)

end LQG.Canonical.CubicDustRegularMassSpectrum
