import Std

/-! Six physical half-spin indices, with 0,1 symmetrized into j=1,
2,3 on old y,z, and 4,5 on the two new exterior plaquette legs.
The true output lies entirely in one positive AL-volume eigenspace. -/
namespace LQG.Canonical.CubicDustSpontaneousVolume
private abbrev V := List Int
private def masks : List Nat :=
  [7,11,19,35,13,21,37,25,41,49,14,22,38,26,42,50,28,44,52,56]
private def flipBits (a b k : Nat) : Nat :=
  if k.testBit a=k.testBit b then k else k ^^^ (2^a+2^b)
private def perm (a b : Nat) (v : V) : V :=
  masks.map (fun k=>v[masks.idxOf (flipBits a b k)]?.getD 0)
private def add (v w : V) : V := List.zipWith (·+·) v w
private def sub (v w : V) : V := List.zipWith (·-·) v w
private def sc (r : Int) (v : V) := v.map (fun x=>r*x)
private def d (a b c : Nat) (v : V) :=
  sub (perm a b (perm b c v)) (perm b c (perm a b v))
private def shift (s : Bool) (v : V) :=
  add (add (d 0 2 3 v) (d 1 2 3 v)) (sc (if s then 1 else -1) (d 4 2 3 v))
/-- Old trivalent tensor times the epsilon cup on new exterior legs. -/
private def f : V := [0,0,-2,2,0,1,-1,1,-1,0,0,1,-1,1,-1,0,-2,2,0,0]
private def r1 : V := [-2,2,0,0,0,1,1,-1,-1,0,0,1,1,-1,-1,0,0,0,-2,2]
private def xf : Bool→V
  | true => [-2,-2,0,4,2,1,-1,1,-1,-2,2,1,-1,1,-1,-2,-4,0,2,2]
  | false => [6,6,-8,-4,-6,1,-1,1,-1,6,-6,1,-1,1,-1,6,4,8,-6,-6]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1200000 in
theorem shiftedProducts : shift true f=r1 ∧ shift false f=sc (-1) r1 ∧
    sc (-1) (shift true r1)=xf true ∧ shift false r1=xf false := by decide
private def trip (v : V) := add v (perm 4 5 v)
private def w : V := [-4,-4,4,4,4,0,0,0,0,-4,4,0,0,0,0,-4,-4,-4,4,4]
theorem trueTripletChannels : trip (xf true)=w ∧ trip (xf false)=sc (-3) w := by decide

/-- Four-angle centered grasp, summed on the two halves of A.
Its physical coefficient is i/4, unchanged by orientation reversal. -/
private def one (a : Nat) (v : V) :=
  add (sub (d a 2 3 v) (d a 4 3 v)) (sub (d a 4 5 v) (d a 2 5 v))
private def newQ (v : V) := add (one 0 v) (one 1 v)
private def qw : V := [-32,32,32,-32,0,0,32,-32,0,0,0,0,32,-32,0,0,32,-32,-32,32]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem exactCreatedVolume : newQ w=qw ∧ newQ qw=sc (-64) w ∧ w≠List.replicate 20 0 := by decide
/-- Qphys=(i/4)newQ; thus Qphys² w=4w and the true volume is ν√2. -/
theorem squaredPhysicalGrasp : (64:Nat)=4*4^2 := by decide
/-- Distinct-volume fourth-root divided difference at a strictly
positive v is nonsingular, including when the other spectral edge is 0. -/
theorem dividedFourth (r v : Rat) :
    (r-v)*(r^3+r^2*v+r*v^2+v^3)=r^4-v^4 := by grind
end LQG.Canonical.CubicDustSpontaneousVolume
