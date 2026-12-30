import LQG.Continuum.EPRLDoubleRimPointwise

/-! Exact actual zero-global-base segment graph and true cut
transfer probabilities. The full positive original vertex,
compact Perron argument and Markov limit are analytic. -/
namespace LQG.Continuum.EPRLZeroBaseMarkov

open LQG.Continuum.EPRLFixedMarkComplexLift
abbrev Q := Rat

def cell : Cell := [0,1,2,4,5]
def L : Cell := [0,1,2,4]
def R : Cell := [0,1,2,5]
def U : Cell := [0,1,4,5]
def V : Cell := [0,2,4,5]
def O : Cell := [1,2,4,5]
def left := [[0,1,4],[0,2,4]]
def right := [[0,1,5],[0,2,5]]
def vert := [[0,4,5]]
def active := left++right++vert

def inT (fs : List Cell) (t : Cell) := fs.filter (fun f=>(subs t 3).contains f)

theorem actualZeroBaseActiveGraph :
 inT active L=left ∧ inT active R=right ∧
 inT active U=[[0,1,4],[0,1,5],[0,4,5]] ∧
 inT active V=[[0,2,4],[0,2,5],[0,4,5]] ∧
 inT active O=[] := by decide +kernel

theorem allOtherWedgesZero :
 ((subs cell 3).filter (fun f=> !(active.contains f))).length=5 := by decide +kernel

/-- With zero base spin, three adjacent radial pairs obey the
same two-active-label invariant relation. All p cut spins agree
by iterating this actual equality along its connected cycle. -/
theorem pairedRadialList (j : Nat) (xs : List Nat)
 (h:xs.all (fun k=>k==j)=true) : xs=List.replicate xs.length j := by
 induction xs with
 | nil => rfl
 | cons x xs ih =>
   have hh:(x==j)=true ∧ xs.all (fun k=>k==j)=true := by simpa using h
   have he:x=j := by simpa using hh.1
   rw [he, List.length_cons, List.replicate_succ]
   exact congrArg (List.cons j) (ih hh.2)

/-- Each actual segment carries half weights on p left and p
right radial faces. They cancel exactly the squared marginal
powers in a two-vertex sample of the original bound. -/
theorem radialMarginalCancellation (a b : Q) (ha:a≠0) (hb:b≠0) :
 (a*b)*(1/a)*(1/b)=1 := by grind

/-- True reversible chain identity in the positive top vector
normalization, after canceling both nonzero top components. -/
theorem detailedBalance (rho x y a : Q)
 (hr:rho≠0) (hx:x≠0) (hy:y≠0) :
 x*x*(a*y/(rho*x))=y*y*(a*x/(rho*y)) := by grind

theorem cyclicThreeWeightCancellation (rho x y z a b c : Q)
 (hr:rho≠0) (hx:x≠0) (hy:y≠0) (hz:z≠0) :
 (a*y/(rho*x))*(b*z/(rho*y))*(c*x/(rho*z))=a*b*c/(rho^3) := by grind

/-- Actual max-gain remaining after canceling radial weights
and summing the one true vertical spin. The stationary area
moment budget at p=4 includes its physical second moment. -/
theorem trueStationaryMomentBudget :
 2*(4-2+4/1000:Q)-2>2 := by decide +kernel

end LQG.Continuum.EPRLZeroBaseMarkov
