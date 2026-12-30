import Init.Grind

namespace LQG.Continuum.EPRLUncutRefinedGeometryReadout

/-! Finite incidences and scalar effect inequalities for an uncut but
physically conditioned twelve-cell amplitude. No geometry filter is
secretly identified here with the unmeasured vacuum amplitude. -/

def tets : List (List Nat) :=
 [[1,2,4,5],[2,3,4,5],[1,3,4,5],[1,2,5,6],[2,3,5,6],[1,3,5,6],
  [1,2,6,7],[2,3,6,7],[1,3,6,7],[1,2,4,7],[2,3,4,7],[1,3,4,7]]
def path : List Nat := [0,1,2,5,4,3,6,7,8,11,10,9]
def overlap (i j : Nat) : Nat :=
 ((tets.getD i []).filter (fun a => (tets.getD j []).contains a)).length

theorem trueConnectedProbe :
    path.length=12 ∧ (List.range 12).all path.contains=true ∧
    (List.range 11).all (fun k=>decide (overlap (path.getD k 0)
                                 (path.getD (k+1) 0)=3))=true := by decide +kernel

/-- No mixed chirality can evade every measured boundary face along the path.
The all-flipped constant assignment has its separate telescoping face tag. -/
theorem stepForcesConstant (chir : Nat → Bool)
    (step : ∀k, k+1<12 → chir (path.getD (k+1) 0)=chir (path.getD k 0)) :
    ∀j,j<12 → chir (path.getD j 0)=chir (path.getD 0 0) := by
  intro j
  induction j with
  | zero => intro h; rfl
  | succ k ih =>
    intro h
    exact (step k h).trans (ih (by omega))

def mass (xs : List (Rat × Rat)) : Rat := (xs.map (fun v=>v.2)).sum
def accepted (xs : List (Rat × Rat)) : Rat := (xs.map (fun v=>v.1*v.2)).sum

/-- Finite quadrature version of a positive coherent resolution weighted
by 0≤cut≤1, evaluated on an arbitrary vector: masses are its squared overlaps. -/
theorem positiveEffect (xs : List (Rat × Rat))
    (physical : ∀p∈xs,0≤p.1 ∧ p.1≤1 ∧ 0≤p.2) :
    0≤accepted xs ∧ accepted xs≤mass xs := by
  induction xs with
  | nil => simp [accepted,mass]
  | cons a tail ih =>
    have h:=physical a (by simp)
    have rest:=ih (by intro p hp; exact physical p (by simp [hp]))
    have lo:=Rat.mul_nonneg h.1 h.2.2
    have hi:=Rat.mul_nonneg (show 0≤1-a.1 by grind) h.2.2
    simp [accepted,mass] at rest ⊢
    grind

theorem trueMargins :
  (1/10000000:Rat)<12533760/2961439840691 ∧ (1:Rat)<1241243320321/1241188794945 ∧
  (1:Rat)<3367258030081/3355087647825 ∧ (9/10:Rat)*5/2>2 := by decide +kernel

end LQG.Continuum.EPRLUncutRefinedGeometryReadout
