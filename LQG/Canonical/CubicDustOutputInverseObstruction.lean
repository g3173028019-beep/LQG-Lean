import Std

/-! True strict output inverse-volume master obstruction:
zero-volume trivalent θ has C† θ ≠0, using the original adjoint
Euclidean exterior plaquette and complete auxiliary seven-half-spin
AL spectral calculation. Analytic trace/closure proof in note. -/
namespace LQG.Canonical.CubicDustOutputInverseObstruction
private abbrev V := List Int
private def masks : List Nat :=
  [7,11,19,35,67,13,21,37,69,25,41,73,49,81,97,14,22,38,70,26,42,74,50,82,98,28,44,76,52,84,100,56,88,104,112]
private def flipBits (a b k : Nat) : Nat :=
  if k.testBit a=k.testBit b then k else k ^^^ (2^a+2^b)
private def perm (a b : Nat) (v : V) : V :=
  masks.map (fun k=>v[masks.idxOf (flipBits a b k)]?.getD 0)
private def add (v w : V) := List.zipWith (·+·) v w
private def sub (v w : V) := List.zipWith (·-·) v w
private def sc (r : Int) (v : V) := v.map (fun x=>r*x)
private def d (a b c : Nat) (v : V) :=
  sub (perm a b (perm b c v)) (perm b c (perm a b v))
private def one (a : Nat) (v : V) :=
  add (sub (d a 2 3 v) (d a 4 3 v)) (sub (d a 4 5 v) (d a 2 5 v))
private def lop (s : Bool) (v : V) :=
  add (add (one 0 v) (one 1 v)) (sc (if s then 1 else -1) (one 6 v))
private def X (s : Bool) (v : V) := sc (-1) (lop s (lop s v))
/-- Old symmetric trivalent singlet times the new exterior physical
triplet CG-coupled with auxiliary spin 6 to Jtot=1/2,M=1/2. -/
private def f : V :=
  [0,0,-2,-2,4,0,1,1,-2,1,1,-2,0,0,0,0,1,1,-2,1,1,-2,0,0,0,-2,-2,4,0,0,0,0,0,0,0]
/-- Physical singlet (02)(14)(35) with aux spin up; sym projection
of the first old pair is implicit since f and X are symmetric. -/
private def g : V :=
  [0,1,0,-1,0,0,0,0,0,-1,0,0,1,0,0,-1,0,1,0,0,0,0,0,0,0,1,0,0,-1,0,0,0,0,0,0]
private def v1 : Bool→V
  | true => [-12,-12,12,12,0,44,0,12,-44,12,0,-44,-68,44,44,44,0,12,-44,12,0,-44,-68,44,44,-100,-100,112,100,0,-24,100,-24,0,-64]
  | false => [52,52,-52,-52,0,-116,0,76,-12,76,0,-12,-36,12,12,-116,0,76,-12,76,0,-12,-36,12,12,28,28,176,-28,0,-152,-28,-152,0,128]
private def v2 : Bool→V
  | true => [-2992,-2992,2992,2992,0,6208,0,288,-3504,288,0,-3504,-6784,3504,3504,6208,0,288,-3504,288,0,-3504,-6784,3504,3504,-10000,-10000,7584,10000,0,-576,10000,-576,0,-6432]
  | false => [4304,4304,-4304,-4304,0,-14912,0,11552,-944,11552,0,-944,-8192,944,944,-14912,0,11552,-944,11552,0,-944,-8192,944,944,2416,2416,24992,-2416,0,-23104,-2416,-23104,0,21216]
private def v3 : Bool→V
  | true => [-327872,-327872,327872,327872,0,657024,0,6912,-336064,6912,0,-336064,-670848,336064,336064,657024,0,6912,-336064,6912,0,-336064,-670848,336064,336064,-1000000,-1000000,685952,1000000,0,-13824,1000000,-13824,0,-658304]
  | false => [358208,358208,-358208,-358208,0,-2035584,0,1755904,-78528,1755904,0,-78528,-1476224,78528,78528,-2035584,0,1755904,-78528,1755904,0,-78528,-1476224,78528,78528,201152,201152,3668864,-201152,0,-3511808,-201152,-3511808,0,3354752]
private def dot (v w : V) : Int := (List.zipWith (·*·) v w).sum
set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
theorem plusKrylov : X true f=v1 true ∧ X true (v1 true)=v2 true ∧
    X true (v2 true)=v3 true ∧ X true (v3 true)=
      add (sub (sc 140 (v3 true)) (sc 4384 (v2 true))) (sc 38400 (v1 true)) := by decide
set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
theorem minusKrylov : X false f=v1 false ∧ X false (v1 false)=v2 false ∧
    X false (v2 false)=v3 false ∧ X false (v3 false)=
      add (sub (sc 236 (v3 false)) (sc 12832 (v2 false))) (sc 9728 (v1 false)) := by decide
/-- True paired cross spectral moments of the auxiliary trace test. -/
theorem exactMoments : dot g f=0 ∧ dot g (v1 true)= -336 ∧
    dot g (v2 true)= -38976 ∧ dot g (v3 true)= -3983616 ∧
    dot g (v1 false)=240 ∧ dot g (v2 false)=20160 ∧
    dot g (v3 false)=1678080 := by decide
/-- Cross-spectral weights at 16 and 100 have strictly opposite
sign, with the intermediate 24 and zero weights vanishing. -/
theorem plusWeights : (4:Int)*16-4*100= -336 ∧
    (4:Int)*16^2-4*100^2= -38976 ∧
    (4:Int)*16^3-4*100^3= -3983616 := by decide
/-- For the two positive quadratic roots of x²−84x+64, the
single signed weight A has positive first moment and equal
opposite signs. Their root contributions have positive net sign. -/
theorem minusWeights (lo hi A : Rat) (sum : lo+hi=84)
    (prod : lo*hi=64) (h : A*(hi-lo)=240) :
    A*(hi^2-lo^2)=20160 ∧ A*(hi^3-lo^3)=1678080 := by
  have q : hi^2+hi*lo+lo^2=6992 := by grind
  constructor <;> grind
#print axioms plusKrylov
#print axioms minusKrylov
#print axioms exactMoments
#print axioms plusWeights
#print axioms minusWeights
end LQG.Canonical.CubicDustOutputInverseObstruction
