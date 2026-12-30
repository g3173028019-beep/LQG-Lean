import Std
namespace LQG.Canonical.CubicDustOpticalClock

/-- Orthonormal (normal,longitudinal) source data. Momentum is defined
as minus the mixed covariant component. Both transverse pressures vanish. -/
structure Beam where
  energy : Rat
  current : Rat
  longitudinal : Rat

def gaussian (e v : Rat) : Beam := ⟨e,v*e,0⟩
def brown (e v : Rat) : Beam := ⟨e,v*e,v*v*e⟩

/-- In units of kappa, the null Ricci contraction for n+s with n·l=-1. -/
def ray (b : Beam) := b.energy-2*b.current+b.longitudinal
/-- In units of kappa, the transverse Ricci trace of the orbit metric. -/
def screen (b : Beam) := b.energy-b.longitudinal
/-- Covariant tensor squared in an orthonormal longitudinal block. -/
def square (b : Beam) :=
  b.energy*b.energy-2*b.current*b.current+b.longitudinal*b.longitudinal

theorem opticalFromScreen (b : Beam) :
    ray b = 2*(b.energy-b.current)-screen b := by
  dsimp [ray,screen]; grind

theorem sameConstraintRows (e v : Rat) :
    (gaussian e v).energy=(brown e v).energy ∧
      (gaussian e v).current=(brown e v).current := ⟨rfl,rfl⟩

theorem brownRay (e v : Rat) : ray (brown e v) = e*(1-v)*(1-v) := by
  dsimp [ray,brown]; grind

theorem gaussianRay (e v : Rat) : ray (gaussian e v) = e*(1-2*v) := by
  dsimp [ray,gaussian]; grind

theorem rayGap (e v : Rat) :
    ray (brown e v)-ray (gaussian e v) = e*v*v := by
  dsimp [ray,brown,gaussian]; grind

theorem screenRest (e v eps : Rat) (h : v*v+eps*eps=1) :
    screen (brown e v)=e*eps*eps := by
  dsimp [screen,brown]
  calc
    _ = e*(1-v*v) := by grind
    _ = e*(eps*eps) := by rw [show 1-v*v=eps*eps by grind]
    _ = _ := by grind

theorem brownSquare (e v : Rat) :
    square (brown e v) = (e-e*v*v)*(e-e*v*v) := by
  dsimp [square,brown]; grind

/-- A regular timelike witness, not a value substituted at a square-root
singularity: speed 4/5, gamma=5/3, common positive ADM energy one. -/
theorem tiltedWitness :
    ray (gaussian 1 (4/5)) = -3/5 ∧ ray (brown 1 (4/5)) = 1/25 ∧
    screen (gaussian 1 (4/5)) = 1 ∧ screen (brown 1 (4/5)) = 9/25 ∧
    square (gaussian 1 (4/5)) = -7/25 ∧ square (brown 1 (4/5)) = 81/625 := by
  decide +kernel

#print axioms opticalFromScreen
#print axioms screenRest
#print axioms tiltedWitness
end LQG.Canonical.CubicDustOpticalClock
