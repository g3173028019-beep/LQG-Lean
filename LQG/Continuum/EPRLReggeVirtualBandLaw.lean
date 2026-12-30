import Init.Grind

/-! Distribution, not just an RMS estimate, of the difference between the
two genuinely transported large virtual spins of the near-null Gauss node. -/
namespace LQG.Continuum.EPRLReggeVirtualBandLaw

/-- Real unnormalised oscillator monomials: X e_k=e_(k+1)+k e_(k-1). -/
def amp : Nat → Nat → Nat
| 0,k => if k=0 then 1 else 0
| n+1,0 => amp n 1
| n+1,k+1 => amp n k+(k+2)*amp n (k+2)
theorem vacuum_path_moments :
 (List.range 9).map (fun n=>amp n 0)=[1,0,1,0,3,0,15,0,105] := by decide +kernel

def u2 (lambda x : Rat) := 1+lambda*(1-x^2)
def qvar (lambda c d x : Rat) := 2*lambda*(1-x^2)*(c^2+d^2*x^2)
def pairNum (lambda c d x : Rat) := lambda*(1-x^2)*(c^2+d^2*x^2)
theorem pair_covariance_scaling (lambda c d x : Rat) :
 2*qvar lambda c d x=4*pairNum lambda c d x := by
 unfold qvar pairNum
 grind
theorem nongeneric_single_gaussian :
 pairNum (25/16) (5/4) 1 0/u2 (25/16) 0=625/656 ∧
 pairNum (25/16) (5/4) 1 1=0 := by decide +kernel

theorem fourth_cumulant_mixing (p v w : Rat) :
 3*(p*v^2+(1-p)*w^2)-3*(p*v+(1-p)*w)^2=3*p*(1-p)*(v-w)^2 := by grind
#print axioms vacuum_path_moments
#print axioms pair_covariance_scaling
#print axioms fourth_cumulant_mixing
end LQG.Continuum.EPRLReggeVirtualBandLaw
