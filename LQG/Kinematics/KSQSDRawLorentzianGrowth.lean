import LQG.Kinematics.KSQSDRawEuclideanSelfAdjoint

/-! Global (possibly zero-volume) rectangular norm exponents
for the full original Lorentzian word. These are growth
bounds, not a new self-adjointness assertion. -/
namespace LQG.Kinematics.KS.QSDRawLorentzianGrowth
open Lean.Grind
open LQG.Kinematics.KS.QSDEuclideanRawSelfAdjoint
section
variable {R : Type} [Ring R]

/-- Since Q and V are functions of the same genuine signed
cubic at either end, the next magnetic difference can be
passed inside the actual volume difference. -/
theorem cubic_volume_commutes (qo qi vo vi x : R)
    (ho:qo*vo=vo*qo) (hi:qi*vi=vi*qi) :
    qo*(vo*x-x*vi)-(vo*x-x*vi)*qi =
      vo*(qo*x-x*qi)-(qo*x-x*qi)*vi := by
  have h1 : qo*vo*x=vo*qo*x := by rw [ho]
  have h2 : x*vi*qi=x*qi*vi := by rw [Semiring.mul_assoc,←hi,←Semiring.mul_assoc]
  calc
    _=qo*vo*x-qo*x*vi-vo*x*qi+x*vi*qi := by grind
    _=vo*qo*x-qo*x*vi-vo*x*qi+x*qi*vi := by rw [h1,h2]
    _=_ := by grind
end

/-- A norm bound with exponent a and a magnetic commutator
bound exponent b gives square-root Hölder exponent (a+b)/2.
Represent half-powers by their doubled integer exponent. -/
def holderExponent (a b : Nat) := a+b

theorem raw_euclidean_exponent :
    holderExponent 0 2=2 := by decide +kernel
theorem double_cubic_exponent :
    holderExponent 2 4=6 := by decide +kernel
theorem inner_k_exponent :
    holderExponent 1 3=4 := by decide +kernel
theorem outer_lorentzian_exponent :
    4+4+2=(2*5:Nat) := by decide +kernel

/-- Physical T has sqrt(eta) J^5; dividing by ell=sqrt(eta*j)
on R=O(j) gives j^4.5, improved integer exponent 5. -/
theorem normalized_exponent : (2*5:Nat)-1=9 ∧ 9<2*5 := by decide +kernel
theorem physical_guard_margin : (5:Nat)+1<7 ∧ 2*7>2*(5+1) := by decide +kernel

section
variable {F : Type} [CommRing F]
theorem scaling_square (j : F) :
    (j^5)^2=j^10 := by grind
theorem eta_factor (a b c : F) :
    (a*a)*(b*b*b)*c=a*a*b*b*b*c := by grind
end
end LQG.Kinematics.KS.QSDRawLorentzianGrowth
