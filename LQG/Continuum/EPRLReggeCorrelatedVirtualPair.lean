import Init.Grind

/-! Two large virtual labels of a genuine Gauss tetrahedron do not vary
independently. Exact boost-Jacobi Casimir variance used for its pair width. -/
namespace LQG.Continuum.EPRLReggeCorrelatedVirtualPair

def lift (l j m rho : Rat) :=
 (l^2-j^2)*(l^2+rho^2)*(l^2-m^2)/(l^2*(4*l^2-1))
def betaM (l j m rho : Rat) := rho*j*m/(l*(l+1))
def meanQ (j m rho s : Rat) :=
 j*(j+1)+s^2*(j*(j+1)-m^2+j+1+rho^2-
 (betaM j j m rho)^2-lift (j+1) j m rho)
def varQ (j m rho c s : Rat) :=
 lift (j+1) j m rho *
 (4*c^2*s^2*(j+1)^2+s^4*((betaM j j m rho+betaM (j+1) j m rho)^2+lift (j+2) j m rho))

theorem original_actual_nonminimal_casimir_moments :
 meanQ (3/2) (1/2) 2 (3/4)=669/80 ∧
 varQ (3/2) (1/2) 2 (5/4) (3/4)=3398121/89600 := by decide +kernel

theorem two_leg_gauss_casimir (X j beta s : Rat) :
 X+(2*s^2/3)*(X+beta^2*X+2*(j+1)*(1+beta^2)) =
 (1+(2*s^2/3)*(1+beta^2))*X+(4*s^2/3)*(j+1)*(1+beta^2) := by grind
theorem pair_squared_difference (a b ma mb : Rat) :
 (a-ma)^2+(b-mb)^2-2*(a-ma)*(b-mb)+
 2*((a-ma)-(b-mb))*(ma-mb)+(ma-mb)^2=(a-b)^2 := by grind

#print axioms original_actual_nonminimal_casimir_moments
#print axioms two_leg_gauss_casimir
end LQG.Continuum.EPRLReggeCorrelatedVirtualPair
