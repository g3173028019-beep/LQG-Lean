import LQG.SpinFoam.MelonCyclePhaseField
import LQG.SpinFoam.MelonChartCycleBudget

/-! Explicit local real phase-coordinate inverse for every actual
Gauss-support chart. In logarithmic phase coordinates use additive
cycle sums rather than circle products. Four triangular plus two
square sums form an invertible six-dimensional linear map in each
positive sector. The four apex triangles are completed by the
two genuine edge phases on 01,02; the remaining edge phases are
solved explicitly. This is the algebraic full-rank block of the
regular physical cycle phase inverse-function theorem. -/
namespace LQG.SpinFoam.ClosedTransport
open Lean.Grind
variable {K : Type} [Field K]

def cycleSums (z : EdgePhases K) : CyclePhases K :=
  ⟨z.d+z.e+z.f,z.b+z.c+z.f,z.a+z.c+z.e,z.a+z.b+z.d,
   z.b+z.c+z.d+z.e,z.a+z.c+z.d+z.f,z.a+z.b+z.e+z.f⟩

def sumPhaseRelation (t : CyclePhases K) : Prop :=
  t.t0+t.t1+t.t2+t.t3=t.q0+t.q1+t.q2

theorem cycle_sum_relation (z : EdgePhases K) : sumPhaseRelation (cycleSums z) := by
  simp only [sumPhaseRelation,cycleSums];grind

def additiveLift (t : CyclePhases K) : EdgePhases K :=
  let a:=(t.t2+t.t3-t.q0)/2
  let b:=(t.t1+t.t3-t.q1)/2
  let c:=(t.t1+t.t2-t.q2)/2
  ⟨a,b,c,t.t3-a-b,t.t2-a-c,t.t1-b-c⟩

theorem edge_phase_ext {a b : EdgePhases K}
    (h0:a.a=b.a) (h1:a.b=b.b) (h2:a.c=b.c)
    (h3:a.d=b.d) (h4:a.e=b.e) (h5:a.f=b.f) : a=b := by
  cases a;cases b
  dsimp only at *
  simp only [h0,h1,h2,h3,h4,h5]

theorem additive_lift_left (z : EdgePhases K) (h2:(2:K)≠0) :
    additiveLift (cycleSums z)=z := by
  apply edge_phase_ext <;> simp only [additiveLift,cycleSums] <;> grind

theorem additive_lift_right (t : CyclePhases K) (h2:(2:K)≠0)
    (h:sumPhaseRelation t) : cycleSums (additiveLift t)=t := by
  unfold sumPhaseRelation at h
  apply cycle_ext <;> simp only [additiveLift,cycleSums] <;> grind

structure SixCoordinates (K : Type) where
  t0 : K
  t1 : K
  t2 : K
  t3 : K
  x : K
  y : K

theorem six_coordinate_ext {a b : SixCoordinates K}
    (h0:a.t0=b.t0) (h1:a.t1=b.t1) (h2:a.t2=b.t2)
    (h3:a.t3=b.t3) (hx:a.x=b.x) (hy:a.y=b.y) : a=b := by
  cases a;cases b
  dsimp only at *
  simp only [h0,h1,h2,h3,hx,hy]

def positiveCycleDrop (s : Fin 3) (t : CyclePhases K) : SixCoordinates K :=
  ⟨t.t0,t.t1,t.t2,t.t3,
    if s=0 then t.q1 else if s=1 then t.q2 else t.q0,
    if s=0 then t.q2 else if s=1 then t.q0 else t.q1⟩

def positiveCycleFill (s : Fin 3) (t : SixCoordinates K) : CyclePhases K :=
  let missing:=t.t0+t.t1+t.t2+t.t3-t.x-t.y
  if s=0 then ⟨t.t0,t.t1,t.t2,t.t3,missing,t.x,t.y⟩
  else if s=1 then ⟨t.t0,t.t1,t.t2,t.t3,t.y,missing,t.x⟩
  else ⟨t.t0,t.t1,t.t2,t.t3,t.x,t.y,missing⟩

private theorem three_cases (s :Fin 3) : s=0 ∨ s=1 ∨ s=2 := by
  have H:s.val=0 ∨ s.val=1 ∨ s.val=2 := by omega
  rcases H with H|H|H
  · exact Or.inl (Fin.ext H)
  · exact Or.inr (Or.inl (Fin.ext H))
  · exact Or.inr (Or.inr (Fin.ext H))

theorem sector_filled_relation (s:Fin 3) (t:SixCoordinates K) :
    sumPhaseRelation (positiveCycleFill s t) := by
  rcases three_cases s with rfl|rfl|rfl <;>
    simp [positiveCycleFill,sumPhaseRelation] <;> grind

theorem sector_drop_fill (s:Fin 3) (t:SixCoordinates K) :
    positiveCycleDrop s (positiveCycleFill s t)=t := by
  rcases three_cases s with rfl|rfl|rfl <;> cases t <;> rfl

theorem sector_fill_drop (s:Fin 3) (t:CyclePhases K) (h:sumPhaseRelation t) :
    positiveCycleFill s (positiveCycleDrop s t)=t := by
  unfold sumPhaseRelation at h
  rcases three_cases s with rfl|rfl|rfl <;>
    apply cycle_ext <;> simp [positiveCycleFill,positiveCycleDrop] <;> grind

def positiveLinearChart (s:Fin 3) (z:EdgePhases K) := positiveCycleDrop s (cycleSums z)
def inversePositiveLinearChart (s:Fin 3) (t:SixCoordinates K) := additiveLift (positiveCycleFill s t)

theorem positive_chart_left_inverse (s:Fin 3) (z:EdgePhases K) (h2:(2:K)≠0) :
    inversePositiveLinearChart s (positiveLinearChart s z)=z := by
  unfold inversePositiveLinearChart positiveLinearChart
  rw [sector_fill_drop s _ (cycle_sum_relation z),additive_lift_left z h2]

theorem positive_chart_right_inverse (s:Fin 3) (t:SixCoordinates K) (h2:(2:K)≠0) :
    positiveLinearChart s (inversePositiveLinearChart s t)=t := by
  unfold inversePositiveLinearChart positiveLinearChart
  rw [additive_lift_right _ h2 (sector_filled_relation s t),sector_drop_fill]

def apexLinearChart (z:EdgePhases K) : SixCoordinates K :=
  ⟨(cycleSums z).t0,(cycleSums z).t1,(cycleSums z).t2,(cycleSums z).t3,z.a,z.b⟩

def inverseApexLinearChart (t:SixCoordinates K) : EdgePhases K :=
  let a:=t.x
  let b:=t.y
  let c:=(t.t1+t.t2+t.t3-t.t0)/2-a-b
  ⟨a,b,c,t.t3-a-b,t.t2-a-c,t.t1-b-c⟩

theorem apex_chart_left_inverse (z:EdgePhases K) (h2:(2:K)≠0) :
    inverseApexLinearChart (apexLinearChart z)=z := by
  apply edge_phase_ext <;> simp only [inverseApexLinearChart,apexLinearChart,cycleSums] <;> grind

theorem apex_chart_right_inverse (t:SixCoordinates K) (h2:(2:K)≠0) :
    apexLinearChart (inverseApexLinearChart t)=t := by
  apply six_coordinate_ext <;> simp only [inverseApexLinearChart,apexLinearChart,cycleSums] <;> grind

#print axioms additive_lift_left
#print axioms additive_lift_right
#print axioms positive_chart_left_inverse
#print axioms positive_chart_right_inverse
#print axioms apex_chart_left_inverse
#print axioms apex_chart_right_inverse
end LQG.SpinFoam.ClosedTransport
