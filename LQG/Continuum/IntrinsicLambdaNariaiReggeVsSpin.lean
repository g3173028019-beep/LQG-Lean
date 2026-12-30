import Init.Grind
/-! Symmetry-reduced actual length Regge rows at an Einstein Nariai
boundary, and the remaining original signed deficit equations. -/
namespace LQG.Continuum.IntrinsicLambdaNariaiReggeVsSpin

def a : Rat := 5439/32
def c : Rat := 256

def r0 (x y z u : Rat) := -a*(y+z)-c*u
def r1 (x y z u : Rat) := -a*(x+z)-c*u
def r2 (x y z u : Rat) := -a*(x+y)-c*u
def r3 (x y z u : Rat) := -c*(x+y+z)

theorem original_even_block_injective (x y z u : Rat)
  (h₀ : r0 x y z u=0) (h₁ : r1 x y z u=0)
  (h₂ : r2 x y z u=0) (h₃ : r3 x y z u=0) :
  x=0 ∧ y=0 ∧ z=0 ∧ u=0 := by
  unfold r0 a c at h₀
  unfold r1 a c at h₁
  unfold r2 a c at h₂
  unfold r3 c at h₃
  grind

theorem even_determinant :
  -3*a^2*c^2 = -5679882432 := by decide +kernel

def f0 (b12 b13 b23 : Rat) := (1343/32)*b12+128*(b13+b23)
def f1 (b02 b03 b23 : Rat) := (1343/32)*b02+128*(b03+b23)
def f2 (b01 b03 b13 : Rat) := (1343/32)*b01+128*(b03+b13)
def f3 (b01 b02 b12 : Rat) := 128*(b01+b02+b12)

theorem actual_weyl_forces :
  f0 (-2/9) (-1985/36864) (-449/36864) = -160/9 ∧
  f1 (1/9) (641/18432) (-449/36864) = 68/9 ∧
  f2 (1/9) (641/18432) (-1985/36864) = 20/9 ∧
  f3 (1/9) (1/9) (-2/9) = 0 := by decide +kernel

def x : Rat := 4352/48951
def y : Rat := -2944/48951
def z : Rat := -1408/48951
def u : Rat := -1/96

theorem four_independent_rows_satisfied :
  r0 x y z u - 160/9=0 ∧ r1 x y z u + 68/9=0 ∧
  r2 x y z u + 20/9=0 ∧ r3 x y z u=0 := by decide +kernel

def hinge (opposite p q : Rat) := 256*(opposite-p-q)

theorem all_six_hinge_types_nonzero :
  hinge (-449/36864) z u=5413633/783216 ∧
  hinge (-1985/36864) y u=3350785/783216 ∧
  hinge (-2/9) y z= -1670656/48951 ∧
  hinge (641/18432) x u= -4382209/391608 ∧
  hinge (1/9) x z=638720/48951 ∧
  hinge (1/9) x y=1031936/48951 := by decide +kernel

theorem first_center_independent_stress
  (b01 b02 b13 b23 p q r t : Rat) :
  hinge b23 r t + hinge b01 p q -
    hinge b13 q t - hinge b02 p r =
    256*(b01+b23-b02-b13) := by unfold hinge; grind

theorem second_center_independent_stress
  (b01 b03 b12 b23 p q r t : Rat) :
  hinge b23 r t + hinge b01 p q -
    hinge b12 q r - hinge b03 p t =
    256*(b01+b23-b03-b12) := by unfold hinge; grind

#print axioms original_even_block_injective
#print axioms all_six_hinge_types_nonzero
end LQG.Continuum.IntrinsicLambdaNariaiReggeVsSpin
