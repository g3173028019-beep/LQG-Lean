import Init.Grind
import LQG.Continuum.IntrinsicLambdaNariaiReggeVsSpin

/-! Comparison of an actual stationary curved length-Regge hinge with a
spherical-plane transport disk in the same vacuum data. The former has a
hyperbolic, not elliptic, Cartan monodromy. -/
namespace LQG.Continuum.IntrinsicLambdaNariaiBoostBudget
open LQG.Continuum.IntrinsicLambdaNariaiReggeVsSpin

structure Four where
  t : Rat
  x : Rat
  y : Rat
  z : Rat
def g (b d : Four) : Rat := -b.t*d.t+b.x*d.x+b.y*d.y+b.z*d.z
def basis0 : Four := ⟨0,1,0,0⟩
def basis3 : Four := ⟨1/64,1/8,1/4,1/2⟩
def nY : Four := ⟨16,0,1,0⟩
def nZ : Four := ⟨32,0,0,1⟩
def gram2 (b d : Four) := g b b*g d d-(g b d)^2
def biv (b d : Four) : List Rat :=
  [b.t*d.x-b.x*d.t,b.t*d.y-b.y*d.t,b.t*d.z-b.z*d.t,
   b.x*d.y-b.y*d.x,b.x*d.z-b.z*d.x,b.y*d.z-b.z*d.y]

theorem physical_hinge_and_normal_plane :
  gram2 basis0 basis3=1279/4096 ∧ gram2 nY nZ = -1279 ∧
  g nY basis0=0 ∧ g nY basis3=0 ∧ g nZ basis0=0 ∧ g nZ basis3=0 ∧
  biv nY nZ=[0,-32,16,0,0,1] := by decide +kernel

theorem sphere_disk_transverse :
  basis0.t*basis3.x-basis0.x*basis3.t = -(1/64:Rat) := by decide +kernel

def boostAmplitude : Rat := -(hinge (-2/9) y z)/128
theorem actual_regge_boost_excess :
  boostAmplitude=13052/48951 ∧
  1279*boostAmplitude^2=217883666416/2396200401 ∧
  1279*boostAmplitude^2>90 := by decide +kernel

theorem observed_electric_magnetic_ratio :
  ((-32:Rat)^2+16^2)*boostAmplitude^2=1280*boostAmplitude^2 ∧
  1280*boostAmplitude^2-boostAmplitude^2=1279*boostAmplitude^2 := by grind

theorem tilt_magnetic_components (s a b d : Rat) :
  (s*b)^2+(s*d)^2+(s*a)^2=s^2*(a^2+b^2+d^2) := by grind

theorem balanced_boost_pair (clock tilt weight : Rat) :
  weight*clock+(-weight)*clock=0 ∧
  weight*tilt+(-weight)*(-tilt)=2*weight*tilt := by grind

theorem concrete_sharp_tilt :
  (5/4:Rat)^2-(3/4:Rat)^2=1 ∧
  (2/3:Rat)*(5/4)+(-2/3:Rat)*(5/4)=0 ∧
  (2/3:Rat)*(3/4)+(-2/3:Rat)*(-3/4)=1 ∧
  (2/3:Rat)+2/3=4/3 := by decide +kernel

theorem original_tetra_observer_bound :
  1/(61/64:Rat)-1=3/61 ∧ (2/3:Rat)^2/(3/61)=244/27 := by decide +kernel

#print axioms physical_hinge_and_normal_plane
#print axioms actual_regge_boost_excess
#print axioms balanced_boost_pair
end LQG.Continuum.IntrinsicLambdaNariaiBoostBudget
