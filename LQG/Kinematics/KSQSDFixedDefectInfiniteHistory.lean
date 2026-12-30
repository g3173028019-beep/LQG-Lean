import LQG.Kinematics.KSQSDDiagonalNelsonObstruction

/-! Exact determinant ledger for the seven-dimensional physical
fixed-defect angular block. Source coefficients replay independently.
This is not an invariant-seven-state replacement of the Hamiltonian. -/
namespace LQG.Kinematics.KSQSDFixedDefectInfiniteHistory
open Lean.Grind

def p : Int := 9257329

def bands : List (Int×Int×Int) :=
  [(8993419,501288,6060395),
   (795069,4201988,982300),
   (1417036,7769023,9153156),
   (3243735,6758952,2729081),
   (8470808,291840,5995032),
   (8010725,7906433,6605234)]

def tridiagDets (older newer : Int) : List (Int×Int×Int) → List Int
  | [] => []
  | (a,b,c)::l =>
    let d := (a*newer-b*c*older)%p
    d::tridiagDets newer d l

theorem determinant_ledger :
    tridiagDets 1 3839156 bands =
      [6625589,4721048,6767565,49517,6088611,5959517] := by decide +kernel

theorem determinant_nonzero :
    (tridiagDets 1 3839156 bands).getLast? = some 5959517 ∧
    0<(5959517:Int) ∧ 5959517<p := by decide +kernel

/-- Two volume square-root determinant factors (three powers
each) and the full physical fourteen-power T determinant. -/
theorem determinant_power : (3:Nat)+14+3=20 := by decide +kernel

end LQG.Kinematics.KSQSDFixedDefectInfiniteHistory
