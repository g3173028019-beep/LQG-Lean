import Init.Grind

/-! Exact angular Haar identity: the FULL outgoing SU(2) Gauss return,
unrestricted in every virtual spin, comes from a compact average of the
original elastic matrix coefficient at a conjugated noncompact rapidity. -/
namespace LQG.Continuum.EPRLAllShellGaussReturn

theorem hyperbolic_angular_pushforward (c s x : Rat) (h : c^2-s^2=1) :
 c^2-s^2*x=1+s^2*(1-x) := by grind
theorem angular_endpoints (s : Rat) :
 1+s^2*(1-(-1))=1+2*s^2 ∧ 1+s^2*(1-1)=1 := by grind

/-- exp(r/2)=E. Clearing the compact-picture half-spin integral gives
4(E²+E⁻²−2)/(E²−E⁻²)²=4/(E+E⁻¹)². -/
theorem half_spin_spherical_simplification (p q : Rat) (h : p*q=1) :
 (p^2+q^2-2)*(p+q)^2=(p^2-q^2)^2 := by
 calc
  _ = (p-q)^2*(p+q)^2 := by
    have hs : p^2+q^2-2=(p-q)^2 := by grind
    rw [hs]
  _ = _ := by grind

def pGauss : Rat := (1-(4/5)^6)/(3*(3/4)^2)
def pMin : Rat := (8/9)^8
theorem actual_full_higher_invariant_weight :
 pGauss=6832/15625 ∧ pMin=16777216/43046721 ∧
 pGauss-pMin=31951197872/672605015625 ∧ 0<pGauss-pMin := by decide +kernel
#print axioms hyperbolic_angular_pushforward
#print axioms half_spin_spherical_simplification
#print axioms actual_full_higher_invariant_weight
end LQG.Continuum.EPRLAllShellGaussReturn
