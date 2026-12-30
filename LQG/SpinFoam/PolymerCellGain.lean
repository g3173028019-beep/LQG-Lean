import Std
namespace LQG.SpinFoam.PolymerCellGain
private def pos (x : Nat) : Nat := if x=0 then 0 else 1
private def opG (m q : Nat) : Nat := m+pos (q-m)
private def pairG (m a b : Nat) : Nat :=
 max (opG m a + pos b) (opG m b + pos a)
private def b (s k : Nat) : Nat := (s/2^k)%2
private def gains (s : Nat) : Bool := Id.run do
 let a:=b s 0; let b':=b s 1; let c:=b s 2
 let d:=b s 3; let e:=b s 4; let f:=b s 5
 let p:=b s 6; let q:=b s 7; let r:=b s 8; let t:=b s 9
 let i:=a+b'+c; let j:=a+d+e; let k:=b'+d+f; let l:=c+e+f
 let root:=p+q+r+t
 let ns:=[i+p,j+q,k+r,l+t]
 if a+f=0 || root=1 || ns.contains 1 || (root>0 && ns.contains 0) then return true
 return decide (4≤pairG a i j + pairG f k l)
private def exhaustive : Bool := (List.range 1024).all gains
set_option maxRecDepth 9000 in
set_option maxHeartbeats 2000000 in
theorem allAdmissibleK5 : exhaustive=true := by decide +kernel
theorem weightedPowers : (12*4+4*6:Nat)=72 ∧ (12*2+4*3:Nat)=36 ∧
 (2^12*2^18*2^8:Nat)=2^38 := by decide
#print axioms allAdmissibleK5
end LQG.SpinFoam.PolymerCellGain
