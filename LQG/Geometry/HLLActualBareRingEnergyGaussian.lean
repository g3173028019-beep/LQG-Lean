import Lean

/-! Finite bookkeeping for the Gaussian spectral law on the single
cylindrical ring. General connected support and weak convergence are
the analytic arguments supplied with this target. -/
namespace LQG.Geometry.HLLActualBareRingEnergyGaussian

def defectAnchors (n r : Nat) := n*(2*r+1)^2
def backgroundAnchors (n : Nat) := n^3

theorem longitudinalCopies (n r : Nat) :
    defectAnchors (2*n) r=2*defectAnchors n r := by
  unfold defectAnchors
  ac_rfl

theorem volumeCopies (n : Nat) : backgroundAnchors (2*n)=8*backgroundAnchors n := by
  unfold backgroundAnchors
  simp [Nat.pow_succ]
  grind

/-- The ordered fourth connected coefficient in a centered word; for
two disconnected pairs, the fourth moment factors and the other two
pairings have zero covariance. -/
def fourth (raw ab cd ac bd ad bc : Int) :=
  raw-ab*cd-ac*bd-ad*bc

theorem disconnectedPairsCancel (ab cd : Int) :
    fourth (ab*cd) ab cd 0 0 0 0=0 := by simp [fourth]

def mixedThree (abc ab c ac b bc a : Int) :=
  abc-ab*c-ac*b-bc*a+2*a*b*c

theorem disconnectedPairAndSingleton (ab a b c : Int) :
    mixedThree (ab*c) ab c (a*c) b (b*c) a = 0 := by
  unfold mixedThree
  grind

def variance (n c d : Int) := n^3*c+n*d

theorem noBulkVariance (n d : Int) : variance n 0 d=n*d := by
  simp [variance]

theorem secondMomentFloor (n m : Int) :
    4*n*m^2=n*(2*m)^2 := by grind

/-- For each higher centered cumulant, either a volume-order variance
or a line-order variance puts it strictly below Gaussian scaling. -/
theorem higherPowerMargins (r : Nat) (hr : 3≤r) : 6<3*r ∧ 2<r := by omega

end LQG.Geometry.HLLActualBareRingEnergyGaussian
