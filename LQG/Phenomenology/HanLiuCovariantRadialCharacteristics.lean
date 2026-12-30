import Std

/-! Finite sign certificates for the actual Han-Liu covariant mu-bar
spherical Hamiltonian, corresponding to the physical radial characteristic
and Nariai fixed-point inequalities. PDE reduction and Fourier instability
are analytic in the companion note. -/
namespace LQG.Phenomenology.HanLiuCovariantRadialCharacteristics
open Std Lean.Grind

def s5 (x : Rat) : Rat :=
  x-x^3/6+x^5/120-x^7/5040+x^9/362880-x^11/39916800

def s6 (x : Rat) : Rat := s5 x+x^13/6227020800

def c5 (x : Rat) : Rat :=
  1-x^2/2+x^4/24-x^6/720+x^8/40320-x^10/3628800

def c6 (x : Rat) : Rat := c5 x+x^12/479001600

theorem nariai_sine_cosine_endpoint_bracket :
    (745/1000:Rat) < s5 (23/10) ∧ s6 (23/10) < 747/1000 ∧
    (-668/1000:Rat) < c5 (23/10) ∧ c6 (23/10) < -665/1000 ∧
    (675/1000:Rat) < s5 (12/5) ∧ s6 (12/5) < 676/1000 ∧
    (-738/1000:Rat) < c5 (12/5) ∧ c6 (12/5) < -737/1000 := by decide +kernel

theorem nariai_arcsine_endpoint_bracket :
    s6 (381/1000) < (745/2000:Rat) ∧
    (747/2000:Rat) < s5 (383/1000) ∧
    s6 (344/1000) < (675/2000:Rat) ∧
    (676/2000:Rat) < s5 (346/1000) ∧
    (926/1000:Rat) < c5 (383/1000) ∧ c6 (381/1000) < 929/1000 ∧
    (940/1000:Rat) < c5 (346/1000) ∧ c6 (344/1000) < 942/1000 := by decide +kernel

theorem nariai_root_and_cone_bracket :
    (23/10-383/1000:Rat)*(745/1000) >
      4*(929/1000)+668/1000-3 ∧
    (12/5-344/1000:Rat)*(676/1000) <
      4*(940/1000)+737/1000-3 ∧
    (926/1000:Rat)+665/1000 > 1 ∧
    (942/1000:Rat)+738/1000 < 17/10 := by decide +kernel

theorem stationary_equations (s v u A C : Rat)
    (h : s+2*v=0) (hA : (u+C)*s=A) :
    4*(u+C)*v+A= -A := by grind

theorem diffeo_reduced_speed (D d a b : Rat) (hd : d≠0)
    (hD : D=2*d) :
    (a-b)*D=(a-b)*(2*d) := by grind

end LQG.Phenomenology.HanLiuCovariantRadialCharacteristics
#print axioms LQG.Phenomenology.HanLiuCovariantRadialCharacteristics.nariai_root_and_cone_bracket
