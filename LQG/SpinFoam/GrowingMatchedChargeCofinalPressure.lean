import LQG.SpinFoam.ChargedHighPairCofinalPressure

namespace LQG.SpinFoam.GrowingMatchedChargeCofinalPressure
open LQG.SpinFoam.CofinalMixedForestPressure (bit)

def absI (x : Int) : Int := max x (-x)
def nearestPole (j p : Int) : Int := if 0≤p then j else -j

/-- The actual charge p+q lies within the *sum* of the two magnetic
deficits of one of the four signed endpoint sums ±j±k. This is stronger
than losing a power of 1+|charge| in the uncharged line estimate. -/
theorem exact_charge_distance (j k p q : Int)
  (hp : -j ≤ p ∧ p ≤ j) (hq : -k ≤ q ∧ q ≤ k) :
  absI ((p+q)-(nearestPole j p+nearestPole k q))
       ≤ (j-absI p)+(k-absI q) := by
  unfold nearestPole absI
  split <;> split <;> omega

/-- Scale-separated doubled-spin endpoint sums remain away from a genuinely
sublinear local charge, independent of the signs of either low leg. -/
theorem signed_far_gap (u v c A : Int) (hu : A-1 ≤ u) (hv : 0≤v ∧ 2*v≤A)
    (hc : -A ≤ 8*c ∧ 8*c ≤ A) (hA : 16≤A) (t s : Bool) :
    A ≤ 4*absI ((if t then u else -u) + (if s then v else -v) - c) := by
  cases t <;> cases s <;> simp [absI] <;> omega

def score4p (p d i k : Nat) : Nat :=
 p*(i*(2-k)+2*k) + (p-d)*k + (if 0<i && k==0 then 2*p else 0)

/-- General rational local charge rule κ=d/p, κ<1/3. The only erosion of
the axial credit is the square root count of each actually shared matched
exterior charge, allocated across its two incident genuine flags. -/
theorem charged_layer_credit (p d : Nat) (h : 3*d < p)
  (ext mid src tgt : Bool)
  (hadm : bit ext + bit mid + bit src + bit tgt ≠ 1) :
  4*(5*p-d)*bit ext + 3*(5*p-d)*bit mid ≤
  7*score4p p d (bit ext+bit mid) (bit src+bit tgt) := by
  cases ext <;> cases mid <;> cases src <;> cases tgt <;>
    simp_all [bit,score4p] <;> omega

/-- Both vertex valences receive the same strict surplus over their radial
dimension and count when κ<1/3. -/
theorem radial_charge_surplus (p d : Nat) (h : 3*d < p) :
  3*(4*(5*p-d)) = 56*p+4*(p-3*d) ∧
  4*(3*(5*p-d)) = 56*p+4*(p-3*d) ∧
  0 < p-3*d := by omega

#print axioms exact_charge_distance
#print axioms signed_far_gap
#print axioms charged_layer_credit
#print axioms radial_charge_surplus
end LQG.SpinFoam.GrowingMatchedChargeCofinalPressure
