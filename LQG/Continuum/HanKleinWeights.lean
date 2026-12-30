import Init.Grind
/-! Fixed-volume true rank-two Han sector weights and rank-four winding
obstructions. Determinant fixture and finite lower-bound identities;
Morse--Bott normal integration and global holonomy arguments are analytic. -/
namespace LQG.Continuum.HanKleinWeights
def d0 : Nat := 4^4*8^6*12^4*16
def d1 : Nat := 2^2*6^6*10^6*14^2
def d2 : Nat := 4^4*8^8*12^4
def d4 : Nat := 8^16
theorem twisted_cube_ratio :
    d1^2*72057594037927936 = d2*d4*3845937744140625 ∧ d0=22265110462464 := by
  decide +kernel
theorem path_lower_identity (p q : Rat) :
    3+p^2-q^2-2*p*q = 1+(p-q)^2+2*(1-q^2) := by grind
theorem paw_lower_identity (p : Rat) :
    4*(1-p+p^2)=3+(2*p-1)^2 := by grind
theorem matching_trace_identity (p q : Rat) :
    (1+p)*(1+q)+(1-p)*(1-q)-2-p^2-q^2= -(p-q)^2 := by grind
theorem tetrahedral_witness :
    4*6*(1/3:Rat)^2=8/3 ∧ 4*(1-1/2+(1/2:Rat)^2)=3 := by decide +kernel
#print axioms twisted_cube_ratio
#print axioms path_lower_identity
end LQG.Continuum.HanKleinWeights
