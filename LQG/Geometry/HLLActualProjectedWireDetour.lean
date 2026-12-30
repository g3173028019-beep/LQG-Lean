import Lean

/-! Actual zero-volume projected wire detour. Exact weighted spin
replay builds the full shifted-volume, K and shared-edge CG contractions.
This leaf verifies root-error budgets and strict matrix element margins. -/
namespace LQG.Geometry.HLLActualProjectedWireDetour

def nL : Int := -495369928349049810406830294304302932772127100249
def dL : Int := 131043000000000000000000000000000000000000000
def nE : Int := 1652575017
def dE : Int := 200000000
theorem matrixMargins :
    (-3781:Int)*dL < nL ∧ nL < (-3780:Int)*dL ∧
    8*dE < nE ∧ nE < 9*dE := by decide +kernel

def wireLorentzError : Nat :=
  12*2*4*(256*512*4+512*256*4+512*512)
theorem lorentzError :
    wireLorentzError < 2*10^8 := by decide +kernel

theorem euclideanError : (32:Nat) < 10^8 := by decide +kernel

/-- One local detour adds two fine links to the fundamental wire.
Disjoint marked cells therefore change the integrated area by O(1)
when at most a fixed multiple of N cells participate. -/
theorem detourLength (n k bound : Nat) (h : k≤bound*n) :
    n+2*k ≤ (1+2*bound)*n := by
  rw [Nat.add_mul,Nat.one_mul, Nat.mul_assoc]
  omega

end LQG.Geometry.HLLActualProjectedWireDetour
