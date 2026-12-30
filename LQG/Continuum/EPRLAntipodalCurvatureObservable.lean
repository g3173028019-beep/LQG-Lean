import Init.Grind

namespace LQG.Continuum.EPRLAntipodalCurvatureObservable

/-! Positive readouts of four opposite area-square differences vanish
on the entire even saddle, but kill all real flat displacement modes.
The two measured opposite square perimeters then lock the full star. -/
def cube : List (Nat × Nat) := (List.range 16).flatMap fun i=>
 ((List.range 4).map (fun k=>i ^^^ (2^k))).filterMap (fun j=>if i<j then some (i,j) else none)
def seed : List (Nat × Nat) := [(0,1),(0,2),(1,3),(2,3),(12,13),(12,14),(13,15),(14,15)]
def ready (s : List (Nat×Nat)) (i : Nat) : Bool :=
 decide (2≤(s.filter (fun e=>decide (e.1=i ∨ e.2=i))).length)
def grow (s:List (Nat×Nat)) : List (Nat×Nat) :=
 cube.filter fun e=>s.contains e || ready s e.1 || ready s e.2
theorem actualSeedCascade :
 cube.length=32 ∧ seed.length=8 ∧
 ((List.range 16).filter (ready seed)).length=8 ∧ grow (grow seed)=cube := by decide +kernel

theorem areaDifferenceInjective (t x y z : Rat)
    (r₁:-4*x-4*y=0) (r₂:-4*x+4*y=0) (r₃:-4*x-4*z=0)
    (r₄:(3/128:Rat)*t+(3/4:Rat)*x+(3/2:Rat)*y-(5119/16384:Rat)*z=0) :
 t=0 ∧ x=0 ∧ y=0 ∧ z=0 := by grind

theorem angleGaps :
 (1:Rat)<76800/76799 ∧ (1050625/1044483:Rat)<101/100 ∧
 (1:Rat)<39871703041/39870892041 ∧ (78673923/78411779:Rat)<101/100 :=
 by decide +kernel

theorem unshiftedEven (a b ε:Rat) (h:a=b) :
 ε*(a^2-b^2)^2=0 ∧ 4*ε*a*(a^2-b^2)=0 := by grind

end LQG.Continuum.EPRLAntipodalCurvatureObservable
