import LQG.Geometry.ALM2015CollectiveSpinMagneticData
namespace LQG.Geometry.ALM2015UnboundedCollectiveSpinVacuum
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
/-- Exact Casimir row action. Restrict calculation to the
    input magnetic weight; the pair swaps preserve that weight. -/
def casRow (n : Nat) (gs : List Nat) (v : Vec) (r : Nat) : Int :=
  (Int.ofNat gs.length)*(4-Int.ofNat gs.length)*atV v r +
    4*((pairs gs).foldl (fun a (i,j) => a+atV v (swapBits n r i j)) 0)
def spinRows (n : Nat) (gs : List Nat) (c : Int) (weight : Nat) (v : Vec) : Bool :=
  (List.range (2^n)).all fun r =>
     if (List.range n).countP (bit n r)==weight then
       casRow n gs v r == c*atV v r
     else atV v r==0
def abEig : Array Int := #[0,8,0,8,8,24]
def cEig : Array Int := #[0,0,8,8,8,8]
def cdEig : Array Int := #[3,3,3,3,15,15]
def checkChannel (i : Nat) : Bool :=
  let v:=getP i
  spinRows 7 [0,1] 8 3 v && spinRows 7 [2,3] 8 3 v &&
  spinRows 7 [0,1,2,3] abEig[i]! 3 v &&
  spinRows 7 [4,6] cEig[i]! 3 v &&
  spinRows 7 [4,5,6] cdEig[i]! 3 v &&
  spinRows 7 (List.range 7) 3 3 v
end LQG.Geometry.ALM2015UnboundedCollectiveSpinVacuum
