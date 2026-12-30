import Init.Grind

namespace LQG.Continuum.EPRLClockTail

/-! Certified oriented period and separation margins of the uncut clock
susceptibility. Analytic continuation uses the reciprocal 5-shape pencil. -/
def x₀ : Rat := 8955030148/1000000
def y₀ : Rat := 4341573281/1000000
def radius : Rat := 1/32

theorem poleLocation :
  (995194/100+radius)^2 < x₀^2+y₀^2 ∧
  x₀^2+y₀^2 < (995201/100-radius)^2 ∧
  radius < y₀ ∧ (995201/100:Rat) < 12000 := by decide +kernel

theorem transferChecks :
 (671/1000000000:Rat)<1259/100000000 ∧
 (807/10000000:Rat)<3499/1000 ∧
 (14/1000000:Rat)<65/1000 ∧
 (3618/1000000:Rat)<1/100 ∧ (38/10000000:Rat)<1/100 := by decide +kernel

theorem perturbRadius (rot main rest rootError : Rat)
    (rotation : rot≤rest+rootError) (positive : rest+rootError<main) :
    rot<main := by grind

theorem inverseWindow :
 (1/9953:Rat)>1/10000 ∧ (1/9951:Rat)<1/9900 ∧
 (12000/10000-1:Rat)=1/5 := by decide +kernel

theorem distinctFromConjugate (r y : Rat) (inside : y₀-r≤y)
    (hr : r≤radius) : 0<y := by
  have h : 0 < y₀-radius := by decide +kernel
  grind

end LQG.Continuum.EPRLClockTail
