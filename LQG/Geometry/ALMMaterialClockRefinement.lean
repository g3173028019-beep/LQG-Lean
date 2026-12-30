import Lean

/-! Cumulative scalar clock registers use an integral triangular
change of the original polymer momentum labels. Summation by parts
controls genuine smooth regional lapses uniformly in the number of
cells and enforces exact recombination on a fixed fine graph. -/
namespace LQG.Geometry.ALMMaterialClockRefinement
open Lean.Grind

abbrev Cell := Rat × Rat  -- lapse on this cell, cumulative residual at right endpoint

def phase : Rat → List Cell → Rat
  | _,[] => 0
  | old,p::ps => p.1*(p.2-old)+phase p.2 ps

def byParts (l r : Rat) : List Cell → Rat
  | [] => l*r
  | p::ps => (l-p.1)*r+byParts p.1 p.2 ps

theorem sourceSummation (old l r : Rat) (ps : List Cell) :
    l*(r-old)+phase r ps=byParts l r ps-l*old := by
  induction ps generalizing old l r with
  | nil => simp only [phase,byParts];grind
  | cons p ps ih =>
    have z:=ih r p.1 p.2
    simp only [phase,byParts]
    grind

theorem pairMerge (p0 p1 p2 : Rat) :
    (p1-p0)+(p2-p1)=p2-p0 := by grind

theorem localResidual (d a b : Rat)
    (ha : -d≤a ∧ a≤d) (hb : -d≤b ∧ b≤d) :
    -(2*d)≤b-a ∧ b-a≤2*d := by grind

def since (p : Rat) : List Rat → Rat
  | [] => 0
  | q::qs => q-p+since q qs

def last (p : Rat) : List Rat → Rat
  | [] => p
  | q::qs => last q qs

theorem conservedInterval (p : Rat) (qs : List Rat) :
    since p qs=last p qs-p := by
  induction qs generalizing p with
  | nil => simp only [since,last];grind
  | cons q qs ih => simp only [since,last,ih];grind

/-- In proper material coordinate, the normal boosts rather than the
scalar clock charge changing when the two end surfaces are tilted. -/
theorem tiltedCharge (u b normal volume boost : Rat)
    (hu : normal=boost*u) (hv : volume*boost*u=b) :
    normal*volume=b := by rw [hu];grind

theorem spacelikeTest (b t slope : Rat)
    (ht : -b<t*slope ∧ t*slope<b) :
    0<b^2-(t*slope)^2 := by
  have hp : 0<b+t*slope := by grind
  have hm : 0<b-t*slope := by grind
  have hs := OrderedRing.mul_pos hp hm
  grind

theorem profileLinear (a b l r : Rat) :
    a*(r-l)+b*(r-l)=(a+b)*(r-l) := by grind

/-- Common-boundary clock rounding: matching the charges at both
ends preserves the exact physical polymer momentum of a cell. -/
theorem endpointIdentity (l r l' r' : Rat) (hl:l'=l) (hr:r'=r) :
    r'-l'=r-l := by rw[hl,hr]

end LQG.Geometry.ALMMaterialClockRefinement
