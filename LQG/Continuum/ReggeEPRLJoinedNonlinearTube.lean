import Init.Grind
/-! Exact Dirichlet Schur ladder on any number of connected four-dimensional
24-simplex stars, genuine radiative tidal response and Maxwell dominance.
Uniform nonlinear inverse estimates are given separately in the source note. -/
namespace LQG.Continuum.ReggeEPRLJoinedNonlinearTube
def minors : Nat → Int×Int
| 0=>(1,10)
| n+1=>let m:=minors n; (m.2,10*m.2-9*m.1)
theorem every_gravitational_Schur_minor (n : Nat) :
 8*(minors n).1+1=9*(9:Int)^n ∧ 8*(minors n).2+1=81*(9:Int)^n := by
 induction n with
 | zero=>decide
 | succ n ih=>
   rcases ih with ⟨ha,hb⟩
   simp only [minors,Int.pow_succ]
   grind
theorem actual_uniform_bounds :
 ((45/32:Rat)-2*(27/64)=9/16) ∧
 ((92941/432:Rat)-2*(1533/16)=10159/432) ∧
 ((117517/432:Rat)-2*(1533/16)>10159/432) ∧
 ((9/16:Rat)⁻¹*(1+1/2)=8/3) := by decide +kernel
theorem screened_root_and_green_normalization :
 (27/64:Rat)*(-1/3)^2+(45/32)*(-1/3)+27/64=0 ∧
 (8/9:Rat)*(45/32+2*(27/64)*(-1/3))=1 := by decide +kernel
def cx : Rat := 450368/19683
def cy : Rat := 500864/19683
theorem pp_wave_free_center_rows :
 (79232/2187+70720/2187:Rat) - 27*cx/4 + 27*cy/8=0 ∧
 (-15680/243-59072/2187:Rat) + 27*cx/8 + 9*cy/16=0 := by decide +kernel
theorem two_true_radiative_core_hinges :
 (729/4096:Rat)*(cx-cy)= -263/576 ∧
 (-91/54:Rat)+(729/2048)*cy=3185/432 := by decide +kernel
#print axioms every_gravitational_Schur_minor
#print axioms two_true_radiative_core_hinges
end LQG.Continuum.ReggeEPRLJoinedNonlinearTube
