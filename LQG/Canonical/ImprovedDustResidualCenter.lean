import Std

namespace LQG.Canonical.ImprovedDustResidualCenter

/-- One forward coordinate step on a torus of period p. -/
def step (p u : Nat) := if u+1=p then 0 else u+1

/-- No boundary exception to the checkerboard: this applies also to
the last edge returning to coordinate zero. The two other coordinates
are arbitrary. Hence every positive edge gets exactly one center
minus sign on an even cubic three-torus. -/
theorem evenEdge (N u j k : Nat) (hu : u<2*N) :
    (step (2*N) u+j+k)%2 = 1-(u+j+k)%2 := by
  unfold step
  split <;> omega

def lastSign (x : Bool) : List Bool → Bool
  | [] => x
  | y::ys => lastSign y ys

def edgeSigns (x : Bool) : List Bool → Bool
  | [] => false
  | y::ys => Bool.xor (Bool.xor x y) (edgeSigns y ys)

/-- Every product of the edge center signs telescopes to endpoint
signs; in particular all bare closed holonomies are unchanged. -/
theorem pathCancellation (x : Bool) (ys : List Bool) :
    edgeSigns x ys=Bool.xor x (lastSign x ys) := by
  induction ys generalizing x with
  | nil => cases x <;> rfl
  | cons y ys ih =>
    simp only [lastSign, edgeSigns, ih]
    generalize lastSign y ys = z
    cases x <;> cases y <;> cases z <;> rfl

/-- Units of π/2 for 2b. Equal-mass θ=+π gives 3, θ=−π gives
−3, i.e. 1 modulo four. -/
def quarter (i : Nat) : Int × Int :=
  match i%4 with
  | 0 => (1,0)
  | 1 => (0,1)
  | 2 => (-1,0)
  | _ => (0,-1)

theorem initialJets :
    (quarter 3).1=(quarter 1).1 ∧
    (quarter 3).2= -1 ∧ (quarter 1).2=1 := by decide

/-- Λ=0 exact finite-time normalized volume for the two ordinary
positive-dust representatives. t is τ/(β sqrt Δ), j=±1 is the
initial sin(2b). -/
def volume (j t : Rat) : Rat := 1+8*j*t+32*t^2
def velocity (j t : Rat) : Rat := 8*j+64*t

theorem massFirstIntegral (j t : Rat) (hj : j^2=1) :
    (velocity j t)^2=128*(volume j t-1/2) := by
  unfold velocity volume
  calc
    (8*j+64*t)^2=64*j^2+1024*j*t+4096*t^2 := by grind
    _=128*((1+8*j*t+32*t^2)-1/2) := by rw [hj]; grind

theorem commonMassOppositeVolumes :
    volume (-1) 0=volume 1 0 ∧
    volume (-1) (1/16)=5/8 ∧ volume 1 (1/16)=13/8 := by decide +kernel

end LQG.Canonical.ImprovedDustResidualCenter
