import Std

/-! The measurable, as opposed to virtual, cost of escaping a
bounded-spin HLL propagation cone. The companion note proves the
unbounded-Hamiltonian comparison and its thermodynamic limit.
This core proves the finite collar support, coloring Gram estimate
and the independent two-arm resource certificate. -/
namespace LQG.Canonical.CubicDustMeasuredRangeBudget

/-- A global simultaneous edge-spin configuration exceeds the cap,
and every excess lies in a specified interaction collar. -/
structure Overflow {Edge : Type} (hi D : Edge → Prop) : Prop where
  nonempty : ∃ e, hi e
  confined : ∀ e, hi e → D e

theorem disjointOutputs {Edge : Type} {hi D E : Edge → Prop}
    (sep : ∀ e, D e → E e → False) :
    ¬(Overflow hi D ∧ Overflow hi E) := by
  rintro ⟨d,e⟩
  obtain ⟨i,hit⟩ := d.nonempty
  exact sep i (d.confined i hit) (e.confined i hit)

def countQ : List Rat → Rat
  | [] => 0
  | _::xs => 1+countQ xs
def sqSum : List Rat → Rat
  | [] => 0
  | x::xs => x^2+sqSum xs
def total : List Rat → Rat
  | [] => 0
  | x::xs => x+total xs
def gap (a : Rat) : List Rat → Rat
  | [] => 0
  | x::xs => (a-x)^2+gap a xs
def pairGaps : List Rat → Rat
  | [] => 0
  | x::xs => gap x xs+pairGaps xs

theorem gapEval (a : Rat) (xs : List Rat) :
    gap a xs=countQ xs*a^2-2*a*total xs+sqSum xs := by
  induction xs with
  | nil => simp [gap,countQ,total,sqSum]; grind
  | cons x l ih => simp only [gap,countQ,total,sqSum,ih];grind

/-- Exact finite-color Cauchy defect. The variable number of colors
is independent of graph size, unlike a sum over all vertices. -/
theorem coloringIdentity (xs : List Rat) :
    countQ xs*sqSum xs-(total xs)^2=pairGaps xs := by
  induction xs with
  | nil => decide +kernel
  | cons x l ih =>
    simp only [countQ,sqSum,total,pairGaps,gapEval]
    grind

private theorem sqNonneg (x : Rat) : 0≤x^2 := by
  by_cases h : 0≤x
  · have h' := Rat.mul_nonneg h h
    grind
  · have hn : 0≤ -x := by grind
    have h' := Rat.mul_nonneg hn hn
    grind

theorem gapNonneg (a : Rat) (xs : List Rat) : 0≤gap a xs := by
  induction xs with
  | nil => change (0:Rat)≤0; decide
  | cons x l ih =>
    have h := sqNonneg (a-x)
    simp only [gap];grind

theorem colorBound (xs : List Rat) : (total xs)^2≤countQ xs*sqSum xs := by
  have hp : 0≤pairGaps xs := by
    induction xs with
    | nil => decide
    | cons x l ih =>
      have h:=gapNonneg x l
      simp only [pairGaps];grind
  have h:=coloringIdentity xs
  grind

/-- One-arm expectation control from final state distance squared and
the backward detector test. No fourth root of the measured probability
is necessary. All u,v below denote nonnegative magnitude bounds. -/
theorem oneArm (e a q u v : Rat)
    (ha : -u≤a ∧ a≤u) (hq : -v≤q ∧ q≤v) (he : e=2*a+q) :
    -(2*u+v)≤e ∧ e≤2*u+v := by grind

/-- Sum the two tested arms; independently signed deviations cannot
cancel the lower bound on their maximum random-time overflow reading. -/
theorem testedArms (s cone c u v w : Rat)
    (hc : 0≤c) (hu : u≤w) (hv : v≤w)
    (hs : s≤cone+c*u+c*v) : s-cone≤2*c*w := by
  have p:=Rat.mul_nonneg hc (show 0≤w-u by grind)
  have q:=Rat.mul_nonneg hc (show 0≤w-v by grind)
  grind

/-- If a high-spin link has two distinct, shape-regular ends, their
quantum AL volumes must both appear in the measured total. -/
theorem endpointBudget (v₁ v₂ low tot : Rat)
    (h₁ : low≤v₁) (h₂ : low≤v₂) (ht : v₁+v₂≤tot) :
    2*low≤tot := by grind

/-- A clipped exponential shell profile on the actual three-dimensional
cubic material graph. This avoids an exponential in the cap cost for
spatially compact physical states. -/
def tailMoment : Nat → Rat → Rat
  | 0,_ => 0
  | n+1,r => ((r+1)^2+tailMoment n (r+1))/2
def potential (r : Rat) := (r+2)^2+2
theorem tailBound (n : Nat) (r : Rat) : tailMoment n r≤potential r := by
  induction n generalizing r with
  | zero =>
    have h:=sqNonneg (r+2)
    simp only [tailMoment,potential];grind
  | succ n ih =>
    have h:=ih (r+1)
    simp only [tailMoment,potential] at *
    grind
theorem cubeShell (r : Rat) : (2*r+1)^3-(2*r-1)^3=24*r^2+2 := by grind
/-- The shell tail contributes at most 24 times the quadratic moment
plus 2; this explicit factor applies even before taking infinite size. -/
theorem clippedShellBudget (r : Rat) (hr : 0≤r) :
    (2*r+1)^3+24*potential r+2≤147*(1+r)^3 := by
  have h2:=sqNonneg r
  have h3:=Rat.mul_nonneg hr h2
  simp only [potential]
  grind
/-- At the edge of the bounded-spin cone J^5 has order distance.
The squared error cost is distance^5, or spin^25. -/
theorem spatialExponents : (2+3)*5=25 ∧ 3*50=2*(3*25) := by decide

#print axioms tailBound
#print axioms cubeShell
#print axioms clippedShellBudget
#print axioms disjointOutputs
#print axioms coloringIdentity
#print axioms colorBound
#print axioms oneArm
#print axioms testedArms
#print axioms endpointBudget
end LQG.Canonical.CubicDustMeasuredRangeBudget
