import Init.Grind

/-! The same exact two-wave boost word with the same total rapidity,
in the joint running-spin and repeated simplicity-readout limit. -/
namespace LQG.Continuum.EPRLWaveReturnZenoScaling

structure M where
 a : Rat
 b : Rat
 c : Rat
 d : Rat
 deriving DecidableEq
def mul (p q : M) : M := ⟨p.a*q.a+p.b*q.c,p.a*q.b+p.b*q.d,
 p.c*q.a+p.d*q.c,p.c*q.b+p.d*q.d⟩
def nk (z : Rat) : M := ⟨1,z,0,1⟩
def nl (z : Rat) : M := ⟨1,0,z,1⟩
def cell (z : Rat) := mul (nk z) (nl z)
theorem actual_positive_hermitian_cell (z : Rat) :
 (cell z).a=1+z^2 ∧ (cell z).b=z ∧ (cell z).c=z ∧
 (cell z).d=1 ∧ (cell z).a*(cell z).d-(cell z).b*(cell z).c=1 := by
 unfold cell nk nl mul
 grind
theorem genuine_quadratic_form (x y z : Rat) :
 (1+z^2)*x^2+2*z*x*y+y^2=x^2+(z*x+y)^2 := by grind

/-- c=-(j+1)+i rho. Exact imaginary cancellation at order r²:
(2j+2)c+c² = -((j+1)²+rho²). -/
theorem beta_cumulant_real (j rho : Rat) :
 (2*j+2)*(-(j+1))+(-(j+1))^2-rho^2 = -((j+1)^2+rho^2) ∧
 (2*j+2)*rho+2*(-(j+1))*rho=0 := by grind

def pair (c : Rat) : Nat → Rat × Rat
| 0 => (1,1)
| k+1 => let a:=pair c k
         let t:=a.1*(-2*c)/(2*(k:Rat)+3)
         (t,a.2+t)
def S (c : Rat) (n : Nat) := (pair c n).2
theorem positive_return_probability_and_rank :
 53807950/10^8 < S 1 17 ∧ S 1 18 < 53807952/10^8 ∧
 9047967/10^7 < (S 1 17)^2/(S 2 18) ∧
 (S 1 18)^2/(S 2 17)<9047968/10^7 := by decide +kernel
#print axioms actual_positive_hermitian_cell
#print axioms beta_cumulant_real
#print axioms positive_return_probability_and_rank
end LQG.Continuum.EPRLWaveReturnZenoScaling
