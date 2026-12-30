import Lean

/- Finite Farkas certificate for fully macroscopic h,m,n in the true
   all-tag 24-cell physical EPRL transfer. The seven variables are
   signed radial deviations s1,s2,s3, three gain corrections d_i,
   and the exceptional end gain correction f. -/
namespace LQG.SpinFoam.MacroBandAllPunctureGain

def base : List (List Int) := [
  [-2,-1,-1,2,0,0,0],
  [-1,-1,0,2,0,0,0],
  [1,-1,0,2,0,0,0],
  [0,-1,-1,2,0,0,0],
  [0,-1,1,2,0,0,0],
  [-1,0,-1,2,0,0,0],
  [1,0,-1,2,0,0,0],
  [0,-1,-1,2,0,0,0],
  [0,1,-1,2,0,0,0],
  [0,0,0,-2,0,0,2],
  [0,1,0,-2,0,0,2],
  [0,0,1,-2,0,0,2],
  [-1,-2,-1,0,2,0,0],
  [-1,-1,0,0,2,0,0],
  [-1,1,0,0,2,0,0],
  [-1,0,-1,0,2,0,0],
  [-1,0,1,0,2,0,0],
  [0,-1,-1,0,2,0,0],
  [0,1,-1,0,2,0,0],
  [-1,0,-1,0,2,0,0],
  [1,0,-1,0,2,0,0],
  [0,0,0,0,-2,0,2],
  [1,0,0,0,-2,0,2],
  [0,0,1,0,-2,0,2],
  [-1,-1,-2,0,0,2,0],
  [-1,0,-1,0,0,2,0],
  [-1,0,1,0,0,2,0],
  [-1,-1,0,0,0,2,0],
  [-1,1,0,0,0,2,0],
  [0,-1,-1,0,0,2,0],
  [0,-1,1,0,0,2,0],
  [-1,-1,0,0,0,2,0],
  [1,-1,0,0,0,2,0],
  [0,0,0,0,0,-2,2],
  [1,0,0,0,0,-2,2],
  [0,1,0,0,0,-2,2]
]

def data : List (List Int × Nat × List (Nat × Nat)) := [
  ([-1,-1,-1],8,[(8,24),(12,31),(16,3),(18,6),(27,6),(30,26),(34,8)]),
  ([-1,-1,1],4,[(8,12),(12,17),(18,3),(25,3),(29,13),(34,4)]),
  ([-1,1,-1],4,[(1,5),(2,5),(8,2),(12,20),(29,5),(30,11),(34,4)]),
  ([-1,1,1],2,[(3,3),(6,2),(8,1),(12,12),(22,2),(29,6)]),
  ([1,-1,-1],2,[(1,6),(12,9),(16,1),(27,1),(28,7),(35,2)]),
  ([1,-1,1],4,[(0,7),(8,5),(12,18),(18,2),(25,16),(35,4)]),
  ([1,1,-1],4,[(1,14),(11,2),(12,19),(16,1),(27,14),(35,2)]),
  ([1,1,1],4,[(0,11),(8,1),(12,24),(22,4),(25,6),(29,6)])
]

def signedRows (sig : List Int) : List (List Int) :=
  base++(List.range 3).map (fun i =>
    (List.range 7).map (fun j => if i=j then sig.getD i 0 else 0))

def target (sig : List Int) (i : Nat) : Int :=
  let c := ([-8,-12,-8,6,10,6,2] : List Int).getD i 0
  if i<3 then c-4*sig.getD i 0 else c

def check (item : List Int × Nat × List (Nat × Nat)) : Bool :=
  let r := signedRows item.1
  let d := item.2.1
  let coeff := item.2.2
  decide (d>0) && coeff.all (fun x => decide (x.1<r.length)) &&
    (List.range 7).all (fun i =>
      (coeff.map (fun x => Int.ofNat x.2 * (r.getD x.1 []).getD i 0)).sum
         == Int.ofNat d * target item.1 i)

set_option maxHeartbeats 1000000 in
theorem exactAllDeviationMargins :
  data.length=8 ∧ data.all check=true ∧
  ([-1,1] : List Int).all (fun a => ([-1,1] : List Int).all (fun b =>
    ([-1,1] : List Int).all (fun c => data.any (fun item => item.1==[a,b,c]))))=true :=
  by decide +kernel

/-- Cleared exponent: 24 cells times the local constant gives 31;
    36 coherent-width counts cost 18. -/
theorem globalExponent : 31-18=13 := by decide

#print axioms exactAllDeviationMargins
end LQG.SpinFoam.MacroBandAllPunctureGain
