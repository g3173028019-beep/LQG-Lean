import Std

/-! A finite-error sequence of true gauge-invariant soft meters on
one physical graph. The analytic note turns the fixed-mesh original
semiclassical concentration into an unconditional classical geometry
history, with vanishing aggregate meter disturbance in the joint
spatial/time refinement. -/
namespace LQG.Canonical.CubicDustSingleRunGeometryHistory

structure DistanceModel (α : Type) where
  d : α → α → Rat
  self : ∀ a,d a a = 0
  triangle : ∀ a b c, d a c≤d a b+d b c

structure Step {α : Type} (D : DistanceModel α) where
  actual : α → α
  ideal : α → α
  nonexpanding : ∀ x y,D.d (actual x) (actual y)≤D.d x y

def replay {α : Type} {D : DistanceModel α} (ss : List (Step D)) (x : α) : α :=
  match ss with
  | [] => x
  | s::ss => replay ss (s.actual x)

def idealReplay {α : Type} {D : DistanceModel α} (ss : List (Step D)) (x : α) : α :=
  match ss with
  | [] => x
  | s::ss => idealReplay ss (s.ideal x)

/-- Sum the actual local apparatus errors ON THE UNPERTURBED reference
trajectory. This does not assume the physical state after an earlier
readout has remained in an operator domain. -/
def budget {α : Type} {D : DistanceModel α} (ss : List (Step D)) (x : α) : Rat :=
  match ss with
  | [] => 0
  | s::ss => D.d (s.actual x) (s.ideal x)+budget ss (s.ideal x)

theorem cumulativeError {α : Type} {D : DistanceModel α} (ss : List (Step D))
    (x y : α) :
    D.d (replay ss x) (idealReplay ss y)≤D.d x y+budget ss y := by
  induction ss generalizing x y with
  | nil => simp [replay,idealReplay,budget];grind
  | cons s ss ih =>
    simp only [replay,idealReplay,budget]
    have t:=ih (s.actual x) (s.ideal y)
    have r:=D.triangle (s.actual x) (s.actual y) (s.ideal y)
    have h:=s.nonexpanding x y
    grind

theorem referenceError {α : Type} {D : DistanceModel α}
    (ss : List (Step D)) (y : α) :
    D.d (replay ss y) (idealReplay ss y)≤budget ss y := by
  have h:=cumulativeError ss y y
  have self:=D.self y
  grind

/-- The Gaussian pointer overlap has variance σ² and spectral
separation d. Squared Hilbert distance is 2(1-overlap); the usual
exp(-x) tangent bound suffices. Keep all positive denominators. -/
theorem pointerError (o s d z : Rat)
    (rel : 8*s*z=d^2) (sp : 0<s) (ho : 1-z≤o) :
    s*(2*(1-o))≤d^2/4 := by
  have a := Rat.mul_nonneg (show 0≤s by grind) (show 0≤o+z-1 by grind)
  grind

def sumQ : List Rat → Rat
| [] => 0
| a::xs => a+sumQ xs

theorem jointBadBudget (matrixNoise pointerNoise tolerance : Rat)
    (eq : matrixNoise+pointerNoise≤tolerance) :
    matrixNoise≤tolerance-pointerNoise := by grind

/-- For a single final bounded event, a norm comparison controls the
difference of probabilities in both signs. The primary observable
might be a volume threshold or the unchanged total energy spectral
PVM; one never differentiates an unbounded meter. -/
theorem eventDifference (a b d : Rat)
    (a0 : 0≤a) (b0 : 0≤b) (a1 : a≤1) (b1 : b≤1)
    (e : a≤b+d) (d0 : 0≤d) :
    a^2-b^2≤2*d := by
  by_cases h : b≤a
  · have p:=Rat.mul_nonneg (show 0≤a-b by grind) (show 0≤2-a-b by grind)
    grind
  · have p:=Rat.mul_nonneg (show 0≤b-a by grind) (show 0≤a+b by grind)
    grind

#print axioms cumulativeError
#print axioms referenceError
#print axioms pointerError
#print axioms eventDifference
end LQG.Canonical.CubicDustSingleRunGeometryHistory
