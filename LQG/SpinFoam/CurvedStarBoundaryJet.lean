import Std
namespace LQG.SpinFoam.CurvedStarBoundaryJet
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
private def mask (u : Nat) := u%15+1
private def bit (s i : Nat) : Int := Int.ofNat ((s/2^i)%2)
private def coord (u i : Nat) : Int := if u<15 then bit (mask u) i else -(bit (mask u) i)
private def adj (u v : Nat) : Bool :=
 let a:=mask u; let b:=mask v; let z:=Nat.land a b
 if decide (u<15) == decide (v<15) then (z==a || z==b) else z==0
private def pairs (n : Nat) (ok : Nat→Nat→Bool) := (List.range n).flatMap fun i => (((List.range n).filter (ok i)).map fun j => (i,j))
private def edges := pairs 30 (fun i j => decide (i<j) && adj i j)
private def packed (e : Nat×Nat) : Nat :=
 let u:=e.1;let v:=e.2
 let lin := (List.range 30).flatMap fun k => (List.range 4).map fun i =>
   if k==u then coord u i-coord v i else if k==v then coord v i-coord u i else 0
 let w := (pairs 4 (fun i j=>decide (i<j))).map fun z => coord u z.1*coord v z.2-coord u z.2*coord v z.1
 let sq := (pairs 6 (fun i j=>decide (i≤j))).map fun z => w[z.1]!*w[z.2]!
 (lin++sq).foldr (fun (a : Int) b=> (a%5).toNat+64*b) 0
private def ones : Nat := (64^141-1)/63
private def cut (z m : Nat) := z - m * (Nat.land (z+(32-m)*ones) (32*ones) / 32)
private def axpy (x a y : Nat) := cut (cut (cut (x+20*ones-a*y) 20) 10) 5
private def atSlot (x j : Nat) := (x / 2^(6*j))%64
private def inv (x : Nat) : Nat := if x==2 then 3 else if x==3 then 2 else x
private def appendPivot (bs : List (Nat×Nat×Nat)) (x : Nat) :=
 let z := bs.foldl (fun w q=>let c:=atSlot w q.1; if c==0 then w else axpy w ((c*q.2.1)%5) q.2.2) x
 if z==0 then bs else let j:=z.log2/6; bs++[(j,inv (atSlot z j),z)]
private def cert : Bool :=
 let bs:=(edges.map packed).foldl appendPivot []
 edges.length==150 && bs.length==130 && (bs.map Prod.fst).eraseDups.length==130 && bs.all (fun q=>atSlot q.2.2 q.1*q.2.1%5==1)
/-- 130 distinct unit pivots in the real embedding displacement plus sectional-curvature jet design (mod 5). -/
theorem allCurvatureColumns : cert=true := by decide +kernel
private def p18 (s i : Nat) : Int := let t:=bit s 0
 match i with
 | 0 => 9*t
 | 1 => 32*(bit s 1-3*t)
 | 2 => 32*(bit s 2-5*t)
 | _ => 32*(bit s 3-7*t)
private def stress : List (Nat×Nat×Int) := [(4,14,1),(4,13,1),(4,7,1),(4,15,-2),(12,14,-1),(12,13,-1),(12,15,1),(6,14,-1),(6,7,-1),(6,15,1),(5,13,-1),(5,7,-1),(5,15,1)]
private def force (v i : Nat) : Int := (stress.map fun e=>let z:=e.2.2*(p18 e.1 i-p18 e.2.1 i);if v==e.1 then z else if v==e.2.1 then -z else 0).sum
private def rho (u v : Nat) : Int := let q:=fun s=>p18 s 1-p18 s 0; let t:=fun i=>q u*p18 v i-q v*p18 u i; t 3*t 3-t 2*t 2
/-- One concrete physical boundary stress kills every infinitesimal displacement coordinate but detects this vacuum plane wave. The positive length factor is 3·18^4. -/
theorem actualVacuumStress : (List.range 16).all (fun v=>(List.range 4).all (fun i=>force v i==0))=true ∧ (stress.map fun e=>e.2.2*rho e.1 e.2.1).sum= -69730304 := by decide +kernel
#print axioms allCurvatureColumns
#print axioms actualVacuumStress
private def vp (u i : Nat) : Int := if u<15 then p18 (mask u) i else -(p18 (mask u) i)
private def dsq (u v : Nat) : Int := ((List.range 4).map (fun i=>let a:=vp u i-vp v i; if i==0 then -(a*a) else a*a)).sum
private def tris := edges.flatMap (fun e=>(((List.range 30).filter (fun k=>decide (e.2<k) && adj e.1 k && adj e.2 k)).map (fun k=>(e.1,e.2,k))))
private def areaRow (t : Nat×Nat×Nat) : Nat :=
 let u:=t.1; let v:=t.2.1; let w:=t.2.2;let a:=dsq u v;let b:=dsq u w;let c:=dsq v w
 let ls : List (Int×Nat) := [(b+c-a,packed (u,v)),(a+c-b,packed (u,w)),(a+b-c,packed (v,w))]
 ls.foldl (fun x t=>axpy x ((-t.1)%5).toNat t.2) 0
private def areaCheck : Bool :=
 let rs:=tris.map areaRow; let b:=rs.foldl appendPivot [];let l:=(rs.map (fun r=>r%(64^120))).foldl appendPivot []
 tris.length==240 && l.length==110 && b.length==129 && (appendPivot b (packed (0,14))).length==130
private def qBlind : List Int := [1,-2,-2,-1,-1,0,1,-2,1,0,-1,1,0,1,1,2,-6,6,2,-6,2]
private def moveBlind : List Int := [0,10,2,-6,-6,8,1,-7,-7,9,2,-6,-6,17,0,-7,-7,18,1,-6,-7,15,-1,-12,-7,14,-2,-9,-6,17,9,-8,-7,18,10,-7,-7,15,4,-9,-7,14,7,-10,-7,20,7,-9,-7,23,6,-10,-12,22,6,-10,-9,22,6,-10,-9,12,4,-4,-3,14,5,-3,-2,13,4,-4,-3,5,6,-3,-2,4,5,-4,-2,7,7,2,-2,8,8,-1,-3,5,-3,-2,-2,4,-4,-3,-2,7,2,-1,-2,8,-1,0,-2,2,-1,-1,-2,-1,0,0,3,0,0,0,0,0,0,0]
private def bivPairs := pairs 4 (fun i j=>decide (i<j))
private def symPairs := pairs 6 (fun i j=>decide (i≤j))
private def valueBlind (e : Nat×Nat) : Int :=
 let u:=e.1;let v:=e.2;let w:=bivPairs.map (fun z=>coord u z.1*coord v z.2-coord u z.2*coord v z.1)
 let q:=symPairs.map (fun z=>w[z.1]!*w[z.2]!);let s:=(List.range 4).map (fun i=>(coord u i-coord v i)*(moveBlind[4*u+i]!-moveBlind[4*v+i]!))
 s.sum+(q.zipWith (·*·) qBlind).sum
private def g256 (i j : Nat) : Int := let a : List Int := [1,3,5,7]; -1024*a[i]!*a[j]!+(if i==j && i!=0 then 81 else 0)
private def scalarBlind : Int :=
 let cs:=symPairs.map (fun z=>let a:=bivPairs[z.1]!;let b:=bivPairs[z.2]!;g256 a.1 b.1*g256 a.2 b.2-g256 a.1 b.2*g256 a.2 b.1)
 2*(cs.zipWith (·*·) qBlind).sum
/-- Genuine doubled-area jets after every boundary-node coordinate is allowed to move; one boundary tetrahedral shape adds the missing independent row. -/
theorem areaAndOneShape : areaCheck=true := by decide +kernel
/-- Exact integer null witness, not a numerical null vector; it has NONZERO Ricci scalar. -/
theorem invisibleOnlyOnTwoDiagonals : edges.all (fun e=>valueBlind e==(if e==(0,14) || e==(15,29) then 9 else 0))=true ∧ scalarBlind=10197900 := by decide +kernel
private def h16 (a b c : Int) := 2*(a*b+b*c+c*a)-a*a-b*b-c*c
private def flux16 (L d : Int) := 4*(3*L+d)*L-(2*L+d)*(4*L+d)
theorem finiteAreaMirrors (L d : Int) : h16 L (2*L) (3*L+d)=8*L*L-d*d ∧ flux16 L d-flux16 L (-d)= -4*L*d := by
 constructor <;> simp only [h16,flux16] <;> grind only
#print axioms areaAndOneShape
#print axioms invisibleOnlyOnTwoDiagonals
end LQG.SpinFoam.CurvedStarBoundaryJet
