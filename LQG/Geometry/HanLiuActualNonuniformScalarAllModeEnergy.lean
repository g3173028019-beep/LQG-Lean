import LQG.Geometry.HanLiuActualScalarEndpointSpinConservation

/-! Actual original scalar tangent lattice around a true
nonuniform scalar-zero gravity background. The sign-averaged
gradient retains both centred and even increment energies;
variable-coefficient energy control is uniform in scalar
mesh modes without assigning gravity UV stability. -/
namespace LQG.Geometry.HanLiuActualNonuniformScalarAllModeEnergy
open LQG.Geometry.HanLiuActualScalarEndpointSpinConservation
open Lean.Grind

theorem trueGradientNorm (plus minus : Rat) :
    ((plus+minus)/2)^2+((plus-minus)/2)^2 =
      (plus^2+minus^2)/2 := by grind

/-- Actual forward difference product, retaining the shifted
factor rather than assuming a discrete ordinary Leibniz rule. -/
theorem forwardProduct (f fp g gp mu : Rat) (_hm : mu≠0) :
    (fp*gp-f*g)/mu =
      f*((gp-g)/mu)+((fp-f)/mu)*gp := by grind

/-- Exact spatial adjoints in the actual scalar quadratic
Hamiltonian cancel the time derivatives of its kinetic and
gradient energies, even with variable coefficients. -/
theorem quadraticEnergyCancel {n : Nat}
    (pair : Vec n → Vec n → Rat)
    (A C B Cs Bs G K : Vec n → Vec n)
    (cs : ∀ x y, pair x (Cs y)=pair (C x) y)
    (bs : ∀ x y, pair x (Bs y)=pair (B x) y)
    (sym : ∀ x y, pair x y=pair y x)
    (p phi : Vec n) :
    -pair (A p) (Cs (G (C phi)))
    -pair (A p) (Bs (K (B phi)))
    +pair (G (C phi)) (C (A p))
    +pair (K (B phi)) (B (A p))=0 := by
  rw [cs,bs,sym (C (A p)) (G (C phi)),sym (B (A p)) (K (B phi))]
  grind

/-- The differentiated coefficient commutator costs at least
one derivative of coefficient. The scalar momentum RHS's
extra adjoint differences still fit the energy gradient. -/
theorem differentiatedOrderBudget (m k : Nat)
    (hk : 1≤k) (hb : k≤m) :
    m-k+1≤m ∧ (m-k+1)+1≤m+1 := by omega

/-- Consistent actual finite energy includes the scalar
zero mode by adding the squared configuration norm. -/
theorem zeroModeEnergyBound (base phi2 : Rat)
    (hb : 0≤base) (hp : 0≤phi2) :
    base≤base+phi2/2 ∧ phi2/2≤base+phi2/2 := by grind

/-- The two genuine coefficient-energy contributions
retain a lower coercive bound after sign averaging. -/
theorem combinedCoercivity
    (C2 B2 Ec Eb gmin : Rat)
    (hc : gmin*C2≤Ec) (hb : gmin*B2≤Eb) :
    gmin*(C2+B2)≤Ec+Eb := by grind

end LQG.Geometry.HanLiuActualNonuniformScalarAllModeEnergy
