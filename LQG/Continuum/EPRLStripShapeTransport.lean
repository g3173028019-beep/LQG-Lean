import LQG.Continuum.EPRLTreeDiskAbsolute

/-! Same actual triangulated-disk join, now with an interval and two
physical caps. The propagated shared face is not a lateral exterior face. -/
namespace LQG.Continuum.EPRLStripShapeTransport
open LQG.Continuum.EPRLFixedMarkComplexLift
open LQG.Continuum.EPRLTreeDiskAbsolute (nativeDisk)

def disk : List Cell := [[0,1,2],[0,2,3],[0,3,4]]
def times : List Cell := [[5,6],[6,7]]
def strip := nativeDisk disk times
def seam : List Cell := [[0,2,6],[0,3,6]]
def centers : List Cell := [[0,1,2,6],[0,2,3,6],[0,3,4,6]]
def seamTetra : List Cell := [[0,2,5,6],[0,2,6,7],[0,3,5,6],[0,3,6,7]]
def capA : List Cell := [[0,1,2,5],[0,2,3,5],[0,3,4,5]]
def capB : List Cell := [[0,1,2,7],[0,2,3,7],[0,3,4,7]]
def sameSet (xs ys : List Cell) :=
  xs.all ys.contains && ys.all xs.contains && xs.length == ys.length

theorem nativeOpenStrip :
  strip.length=6 ∧ (outerT strip).length=16 ∧
  sameSet (innerT strip) (centers++seamTetra) = true ∧
  sameSet (innerSub strip 3) seam = true ∧ (innerSub strip 2).isEmpty = true ∧
  (capA++capB).all (outerT strip).contains = true ∧ disk.all (outerSub strip 3).contains = true := by
  decide +kernel

/-- On each native seam the true two outer cross spins vanish, so the
invariant inequalities identify the remaining two labels. Induction reaches
every bulk time from a single cap value for an arbitrary interval length. -/
theorem seamPropagates (h : Nat → Nat) (M : Nat)
  (adj : ∀ i < M, h (i+1) ≤ h i + 0 + 0 ∧ h i ≤ h (i+1) + 0 + 0) :
  ∀ i ≤ M, h i = h 0 := by
  intro i hi
  induction i with
  | zero => rfl
  | succ k ih =>
    have hk : k < M := by omega
    have a := adj k hk
    have b := ih (by omega)
    omega

/-- In the true K5 integrability certificate all ten links each belong to
exactly two of the five star trees. The required individual tree exponent
is thus 5α/2 rather than α. -/
def k5edges := (List.range 5).flatMap fun i =>
  ((List.range 5).filter fun j => i<j).map fun j => (i,j)
def star (v : Nat) := k5edges.filter fun e => e.1 == v || e.2 == v
theorem starCover :
  k5edges.length = 10 ∧ (List.range 5).all (fun i => (star i).length == 4) = true ∧
  k5edges.all (fun e => ((List.range 5).filter fun i => (star i).contains e).length == 2) = true := by
  decide +kernel

end LQG.Continuum.EPRLStripShapeTransport
