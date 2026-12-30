import Lean

/-! Volume-weighted closure defect of the positive scalar kinetic term.
The input pair of each site is its volume weight and the measured
clock-momentum density. No commutation of the dust and scalar
operators at finite color is built into these finite identities. -/
namespace LQG.Geometry.ALMScalarKineticCoarseGraining
open Lean.Grind

abbrev Cell := Rat × Rat
def vol : List Cell → Rat
  | [] => 0
  | p::ps => p.1+vol ps
def charge : List Cell → Rat
  | [] => 0
  | p::ps => p.1*p.2+charge ps
def twiceEnergy : List Cell → Rat
  | [] => 0
  | p::ps => p.1*p.2^2+twiceEnergy ps

def row (u : Rat) : List Cell → Rat
  | [] => 0
  | p::ps => p.1*(u-p.2)^2+row u ps
def pairs : List Cell → Rat
  | [] => 0
  | p::ps => p.1*row p.2 ps+pairs ps

theorem rowFormula (u : Rat) (ps : List Cell) :
    row u ps=vol ps*u^2-2*u*charge ps+twiceEnergy ps := by
  induction ps with
  | nil => simp only [row,vol,charge,twiceEnergy]; grind
  | cons p ps ih => simp only [row,vol,charge,twiceEnergy,ih]; grind

theorem weightedPairDefect (ps : List Cell) :
    vol ps*twiceEnergy ps-(charge ps)^2=pairs ps := by
  induction ps with
  | nil => simp only [vol,charge,twiceEnergy,pairs]; grind
  | cons p ps ih =>
    simp only [vol,charge,twiceEnergy,pairs,rowFormula]
    grind

theorem centeredAtMean (ps : List Cell) (m : Rat)
    (h : vol ps*m=charge ps) :
    row m ps=twiceEnergy ps-vol ps*m^2 := by
  rw [rowFormula,←h]
  grind

/-- A vanishing volume site simply drops out. Strict positivity at a
given pair yields an observable positive excess without an ensemble
interpretation of the refinement. -/
theorem rowNonnegative (u : Rat) (ps : List Cell)
    (h : ∀ p ∈ ps, 0≤p.1) : 0≤row u ps := by
  induction ps with
  | nil => simp [row]
  | cons p ps ih =>
    have hp : 0≤p.1 := h p (by simp)
    have ht := ih (fun q hq => h q (by simp [hq]))
    have hs := OrderedRing.sq_nonneg (a:=u-p.2)
    have hm := OrderedRing.mul_nonneg hp hs
    simp only [row]
    grind

/-- Inserting an independently weighted block preserves the two
additive conserved quantities. The cross term in the total excess
between two individually uniform blocks is the weighted mean jump. -/
theorem mergeUniform (w z u v : Rat) :
    (w+z)*(w*u^2+z*v^2)-(w*u+z*v)^2=w*z*(u-v)^2 := by grind

/-- Match a reference middle charge using two admissible endpoint
frequencies. This version avoids division by a formal zero gap. -/
theorem binaryExcess (a m b θ : Rat)
    (hm : θ*a+(1-θ)*b=m) :
    θ*a^2+(1-θ)*b^2-m^2=(m-a)*(b-m) := by
  rw [←hm]
  grind

theorem positiveResolution (a m b : Rat) (h1 : a<m) (h2 : m<b) :
    0<(m-a)*(b-m) := by
  have ha : 0<m-a := by grind
  have hb : 0<b-m := by grind
  exact OrderedRing.mul_pos ha hb

/-- The microscopic projectors concern the true positive pre-root.
Writing the leading relation in energy rather than frequency units
eliminates both source prefactors. -/
theorem sourceCalibration (s a2 h v g b : Rat)
    (ha : a2=2*s) (hb : s*b=h*v*g) :
    a2*b=2*v*(h*g) := by grind

theorem pairedThreshold (e0 e1 err ε : Rat)
    (h : 2*err<e1-e0) (hε : -err≤ε ∧ ε≤err) :
    e0+ε<(e0+e1)/2 ∧ (e0+e1)/2<e1+ε := by grind

end LQG.Geometry.ALMScalarKineticCoarseGraining
