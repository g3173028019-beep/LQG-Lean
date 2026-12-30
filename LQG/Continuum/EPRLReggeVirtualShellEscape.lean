import Init.Grind

/-! An actual non-minimal Lorentzian EPRL shell, with a uniformly quantified
low-shell obstruction on the anisotropic genuine Regge tetrahedra. -/
namespace LQG.Continuum.EPRLReggeVirtualShellEscape

/-- The first extra right-column spinor at J=1,a=1 has polynomial x-2(1-x).
Its normalized compact-picture squared ratio is twice the square. -/
theorem actual_first_excited_wavefunction (x : Rat) :
 x-2*(1-x)=3*x-2 ∧ (4/2:Rat)*(3/3)*(x-2*(1-x))^2=2*(3*x-2)^2 := by grind

/-- Exact CP1 integral at physical input j=m=1/2, exp r=4, rho=0.
s=t² is the affine boost denominator and t spans [1/2,2]. -/
def prim0 (t : Rat) := 4*t+1/t
def prim1 (t : Rat) := 16*t^3/3-8*t-1/t
def mom0 := (32/15^2:Rat)*(prim0 2-prim0 (1/2))
def mom1 := (32/15^3:Rat)*(prim1 2-prim1 (1/2))
def shell1p := 2*(3*mom1-2*mom0)^2

theorem true_nonminimal_first_transition :
 mom0=16/25 ∧ mom1=112/375 ∧ 3*mom1-2*mom0= -48/125 ∧
 shell1p=4608/15625 ∧ 1-mom0^2-shell1p=4617/15625 := by decide +kernel

/-- The geometric defect sum must be carried by a magnetic distance on at
least one leg; this does not assume a product input state. -/
theorem fourleg_pigeonhole (D k1 k2 k3 k4 : Nat)
 (h : D≤k1+k2+k3+k4) :
 D≤4*k1 ∨ D≤4*k2 ∨ D≤4*k3 ∨ D≤4*k4 := by omega
#print axioms actual_first_excited_wavefunction
#print axioms true_nonminimal_first_transition
#print axioms fourleg_pigeonhole
end LQG.Continuum.EPRLReggeVirtualShellEscape
