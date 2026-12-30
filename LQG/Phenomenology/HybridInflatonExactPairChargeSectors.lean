import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridInflatonExactPairChargeSectors

/-! Circular-mode identities before normalization, occupation and source
operator coefficients. The all-mode spectral and domain results are analytical. -/

section Operator
variable {R : Type} [Ring R]

theorem circular_number_product
    (c cs is its s ss : R) (h : its*is= -(ss*s)) :
    (cs+its)*(c-is)+(cs-its)*(c+is)
     =2*(cs*c+ss*s) := by
  calc
    _ = 2*(cs*c-its*is) := by grind
    _ = _ := by rw [h]; grind

theorem circular_pair_product
    (c is s : R) (hi : is*is= -(s*s)) :
    (c-is)*(c+is)+(c+is)*(c-is)
      =2*(c*c+s*s) := by
  calc
    _ = 2*(c*c-is*is) := by grind
    _ = _ := by rw [hi]; grind

theorem exact_pair_charge_commutation
    (L bplus bminus : R)
    (hp:L*bplus-bplus*L=bplus)
    (hm:L*bminus-bminus*L= -bminus) :
    L*(bplus*bminus)=(bplus*bminus)*L := by
  have eh:L*(bplus*bminus)-(bplus*bminus)*L =
     (L*bplus-bplus*L)*bminus+bplus*(L*bminus-bminus*L) := by grind
  rw [hp,hm] at eh
  have hz:bplus*bminus+bplus*(-bminus)=0 := by grind
  rw [hz] at eh
  grind

theorem pair_commutator_order
    (n e f : R) (h:f*e-e*f=n+1) :
    f*e=e*f+n+1 := by grind

end Operator

section Occupation

theorem charge_preserved_by_creation (np nm : Nat) :
    ((np+1:Nat):Int)-((nm+1:Nat):Int) = (np:Int)-(nm:Int) := by
  omega

theorem charge_preserved_by_annihilation (np nm : Nat)
    (hp:np>0) (hm:nm>0) :
    ((np-1:Nat):Int)-((nm-1:Nat):Int) = (np:Int)-(nm:Int) := by
  omega

theorem plus_circular_sector (r l : Nat) : (r+l)+r=2*r+l := by omega

theorem minus_circular_sector (r l : Nat) : r+(r+l)=2*r+l := by omega

theorem nontrivial_zero_torus_charge :
    (1 : Int)*1+0*1+1*(-1)=0 ∧
    (0 : Int)*1+1*1+1*(-1)=0 := by decide

end Occupation

section Field
variable {R : Type} [Field R] [IsCharP R 0]

theorem neutral_pair_commutator
    (r l : R) :
    (r+1)*(r+l+1)-r*(r+l)=2*r+l+1 := by grind

theorem radial_casimir
    (r l k : R) (hk:2*k=2*r+l+1) :
    4*(k*(k-1)-r*(r+l))=l^2-1 := by grind

theorem radial_number_and_pair_coefficients
    (w wi a d c n1 n2 x1 x2 n e f : R)
    (hn:n=n1+n2) (hx:x1+x2=2*(e+f)) :
    (w+(2*a-d)*wi-c*wi^3/2)*(n1+n2)
       +(a*wi-c*wi^3/4)*(x1+x2)
    = (w+(2*a-d)*wi-c*wi^3/2)*n
       +(2*a*wi-c*wi^3/2)*(e+f) := by grind

theorem radial_constant (w wi a d c ct e : R)
    (h:e= -w/2-a*wi+d*wi/2+c*wi^3/4+ct) :
    2*e= -w-2*a*wi+d*wi+c*wi^3/2+2*ct := by grind

theorem charge_difference_radial_potential
    (B wi l m : R) :
    B*(l^2-1/4)*wi-B*(m^2-1/4)*wi=B*(l^2-m^2)*wi := by grind

theorem polar_laplacian_weight (l : R) :
    (3/4-1/2)-l^2=-(l^2-1/4) := by grind

end Field

#print axioms circular_number_product
#print axioms exact_pair_charge_commutation
#print axioms radial_casimir
#print axioms radial_number_and_pair_coefficients
end LQG.Phenomenology.HybridInflatonExactPairChargeSectors
