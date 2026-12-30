import LQG.Kinematics.ALGowdyLongitudinalMetricPower

/-! Fourth-order induced orbit mass in the two-polarization linearized
compact vacuum sector. The average creates equal Virasoro levels in the
two physical chiralities. Reuse the existing gravitational Fock split
sum rather than counting the oscillator pairs anew. -/
namespace LQG.Kinematics.KS.MilneGravitonMass
open Lean.Grind
open LQG.Kinematics.GowdyLongitudinalMetric

/-- The vacuum-to-level-(n+1,n+1) squared strength before the two
null Green multipliers and the aperture is the square of the genuine
two-polarization chiral oscillator norm. -/
theorem paired_level_weight (n : Nat) :
    36*(splits (n+1 : Int) n)^2
       =(n+1 : Int)^2*((n+1 : Int)^2-1)^2 := by
  calc
    _ = (6*splits (n+1 : Int) n)^2 := by grind only
    _ = _ := by rw [chiral_pair_spectrum]; grind only

variable {R : Type} [CommRing R]

/-- Real and imaginary parts of (1+in)⁻¹, with denominator cleared. -/
theorem null_response (n p q : R) :
    (p+n*q)^2+(q-n*p)^2=(1+n^2)*(p^2+q^2) := by grind only

/-- On the matched vacuum and its (n,n) descendant, the mass form
has diagonal 0,n² and offdiagonal b>0 after rephasing. A positive
superoperator of the classical positive slopes cannot have this form. -/
theorem optimized_witness (n b : R) :
    n^2*b^2-2*b*(n^2*b)= -(n^2*b^2) := by grind only

/-- Actual strictly positive aperture 1+cos(2χ)/2: C₂=1, |z₂|²=1/80.
Vector 320Ω−Υ₂ gives mass −4/102401. -/
theorem physical_negative :
    6*(1:Int)=2*(2^2-1) ∧ 4^2*(1+(2:Int)^2)=80 ∧
    80*(4:Int)-2*320=80*(-4) ∧ (320:Int)^2+1=102401 := by decide

/-- Exact cancellation turning the scaled rectangular-aperture integral
into the positive integral of sin(x)^4/x². -/
theorem aperture_harmonics (C S : R) (circle:C^2+S^2=1) :
    8*S^4=4*(1-(1-2*S^2))-(1-(1-8*S^2*C^2)) := by
  calc
    _ = 8*S^2*(1-C^2) := by
      have hs:S^2=1-C^2 := by grind only
      calc 8*S^4 = 8*S^2*S^2 := by grind only
           _ = 8*S^2*(1-C^2) := by rw [← hs]
    _ = _ := by grind only

end LQG.Kinematics.KS.MilneGravitonMass
