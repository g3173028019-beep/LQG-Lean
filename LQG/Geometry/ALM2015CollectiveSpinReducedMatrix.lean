import LQG.Geometry.ALM2015CollectiveSpinMagneticData
namespace LQG.Geometry.ALM2015UnboundedCollectiveSpinVacuum
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
/-- Integer inner products of the *actual* sparse AL cubic applied
    to the six certified magnetic states. The reduced normalized
    matrix in the analytic proof follows from these exact entries. -/
def expectedA : Array (Array Int) :=
  #[#[0,96,0,0,0,0],#[-96,0,0,0,0,0],
    #[0,0,0,480,1920,0],#[0,0,-480,0,0,-3360],
    #[0,0,-1920,0,0,-480],#[0,0,0,3360,480,0]]

theorem everyActualCubicEntry :
    (List.range 6).all (fun j =>
      let w:=acols[j]!
      (List.range 6).all (fun i => dot 7 (getP i) w==(expectedA[i]!)[j]!)) = true := by decide

/-- All active cubic columns lie exactly in the six-spin-coupling
    span, with cleared denominators. No unknown spectral leakage. -/
def reconstructCol (j : Nat) : Vec := mkV 7 fun r =>
  (List.range 6).foldl (fun a i =>
    a+(360/pnorm[i]!)*(expectedA[i]!)[j]!*atV (getP i) r) 0
theorem everyActualCubicColumn :
    (List.range 6).all (fun j =>
      eqV (scaleV 7 360 acols[j]!) (reconstructCol j)) = true := by decide


#print axioms everyActualCubicEntry
#print axioms everyActualCubicColumn
end LQG.Geometry.ALM2015UnboundedCollectiveSpinVacuum
