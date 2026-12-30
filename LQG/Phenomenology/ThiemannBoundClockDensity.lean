import Std
/-! Signed density readout in a genuine positive scalar-frequency eigenstate:
finite double-commutator and remote paired-link simplifications for the
actual five-band tape. The directed angular matrix provides the true state.
No substitution H ↦ H₊ between the inverse-volume factors. -/
namespace LQG.Phenomenology.ThiemannBoundClockDensity
open Std Lean.Grind

theorem double_commutator_link (weight bi bj : Rat) :
    2*bi*weight*bj-bi^2*weight-weight*bj^2 = -weight*(bi-bj)^2 := by grind

/-- Same-sign remote inverse-volume difference, denominators removed.
The central sign-changing bonds are NOT represented by the remote rule. -/
theorem exterior_bond_weight (x y bi bj : Rat)
    (hi : x*bi=1) (hj : y*bj=1) :
    2*((x+y)/2)*x*y*(bi-bj)^2=(y-x)^2*(bi+bj) := by
  have hab := congrArg (fun z : Rat => z*bj) hi
  have hba := congrArg (fun z : Rat => z*bi) hj
  grind
theorem remote_budget (g : Rat) :
    g*1^2+((1+g)/4)*2^2=1+2*g := by grind
theorem pair_cs (x y : Rat) :
    x^2+y^2-2*x*y=(x-y)^2 := by grind

theorem inner_extrema (h qcut : Rat) (hh : h=1/896) (hc : qcut=1/2000) :
    6*qcut+4*h<1/125 ∧ qcut < 1/1000 := by
  rw [hc,hh]; constructor <;> grind
/-- Constants weakened outward from the directed continuum calculation, not
a normalized density value. Physical normalization is strictly positive. -/
theorem true_negative_margin (core angular inner tail kval : Rat)
    (hcore : core ≤ -(1138/1000)) (hangular : angular ≤ 2048/1000)
    (hinner : 1740/1000 ≤ inner) (htail0 : 0≤tail)
    (bound : tail≤angular-inner) (hk : kval≤3/20) :
    core + ((kval+9)*tail)*(4/27) < -(7/10) := by
  have htail : tail≤2048/1000-1740/1000 := by grind
  have hh:=Rat.mul_le_mul_of_nonneg_right hk htail0
  have h2:=Rat.mul_le_mul_of_nonneg_left htail (by decide : (0:Rat)≤9)
  have h3:=Rat.mul_le_mul_of_nonneg_left htail (show (0:Rat)≤3/20 by grind)
  grind
end LQG.Phenomenology.ThiemannBoundClockDensity
#print axioms LQG.Phenomenology.ThiemannBoundClockDensity.exterior_bond_weight
#print axioms LQG.Phenomenology.ThiemannBoundClockDensity.true_negative_margin
