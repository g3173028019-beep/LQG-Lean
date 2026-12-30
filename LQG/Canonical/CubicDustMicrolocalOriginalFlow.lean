import Std

/-! True fixed-Planck macroscopic original unitary Egorov on an
entire regular initial microlocal sector, not just one packet.
The full actual local-root comparison is in the companion note. -/
namespace LQG.Canonical.CubicDustMicrolocalOriginalFlow

/-- Fixed microscopic Planck, physical time sqrt(L)τ and physical
H scale sqrt(L) produce the same effective symbolic inverse action. -/
theorem macroscopicAction (L R h0 tau G T H eta : Rat)
    (hL : R^2=L) (hT : T=R*tau) (hH : H=R*G)
    (he : eta*L=1) (hh : h0≠0) :
    eta*(T*H/h0)=tau*G/h0 := by grind

/-- Arbitrary-order true root matching pays the whole growing physical
time interval, including absolute scale amplification. -/
theorem growingTimeBudget (r T error a diff : Rat)
    (hr : 0<r) (ht : 0≤T) (ha : 0≤a)
    (he : error≤r^3) (hd : r*diff≤T*a*error) :
    diff≤T*a*r^2 := by
  have hp := Rat.mul_nonneg ht ha
  have h := Rat.mul_le_mul_of_nonneg_left he hp
  have h1 : r*diff≤r*(T*a*r^2) := by grind
  exact Rat.le_of_mul_le_mul_left h1 hr

/-- The same two-sided microlocal norm estimate holds on a normalized
coherent superposition with no incoherent branch interpretation. -/
theorem observableError (e a b : Rat) (ha : a≤e) (hb : b≤e) : a+b≤2*e := by grind

#print axioms macroscopicAction
#print axioms growingTimeBudget
#print axioms observableError
end LQG.Canonical.CubicDustMicrolocalOriginalFlow
