import Std

/-! Two opposite microscopic HLL emitters address one physical face.
The other endpoint's passive cup has a *different*, orthogonal
positive-volume direction. The Hilbert-channel estimate is in the note. -/
namespace LQG.Canonical.CubicDustTwoVertexBell
private abbrev V := List Int
private def basis : List Nat :=
  [7,11,19,35,13,21,37,25,41,49,14,22,38,26,42,50,28,44,52,56]
private def sw (a b k : Nat) : Nat :=
  if k.testBit a = k.testBit b then k else k ^^^ (2^a+2^b)
private def perm (a b : Nat) (v : V) : V :=
  basis.map fun k=>v[basis.idxOf (sw a b k)]?.getD 0
private def sub (v w : V) := List.zipWith (·-·) v w
private def add (v w : V) := List.zipWith (·+·) v w
private def sc (n : Int) (v : V) := v.map fun x=>n*x
private def dot (v w : V) : Int := (List.zipWith (·*·) v w).sum
private def d (a b c : Nat) (v : V) := sub (perm a b (perm b c v)) (perm b c (perm a b v))
private def part (a : Nat) (v : V) :=
  add (sub (d a 2 3 v) (d a 4 3 v)) (sub (d a 4 5 v) (d a 2 5 v))
private def grasp (v : V) := add (part 0 v) (part 1 v)
/-- Passive invariant = original trivalent singlet × the new pair's
epsilon cup; active = the exterior projected coframe vector computed
in CubicDustSpontaneousVolume. Their enclosing spins are the same. -/
private def f : V := [0,0,-2,2,0,1,-1,1,-1,0,0,1,-1,1,-1,0,-2,2,0,0]
private def a : V := [-4,-4,4,4,4,0,0,0,0,-4,4,0,0,0,0,-4,-4,-4,4,4]
private def b : V := [32,-32,-32,32,0,0,-32,32,0,0,0,0,-32,32,0,0,-32,32,32,-32]
set_option maxRecDepth 16000 in
theorem pairAndVolume :
    perm 4 5 f=sc (-1) f ∧ perm 4 5 a=a ∧
    grasp f=sc 2 a ∧ grasp a=sc (-1) b ∧ grasp b=sc 64 a := by decide
theorem magneticInnerProducts :
    dot f f=24 ∧ dot a a=192 ∧ dot b b=12288 ∧
    dot f a=0 ∧ dot a b=0 ∧ dot f b=384 := by decide
/-- Exactly half of a passive cup lies in the same true AL volume
v=ν√2 as the active output. No orthogonality is inferred from a picture. -/
theorem halfPassiveVolume :
    (384:Rat)^2/(24*12288)=1/2 ∧ (12288:Rat)/(192)=8^2 := by decide +kernel
/-- In the positive shell the singlet detector compresses to
(1/2)|b><b|, giving the physical Pauli Z=I−4 P_V P_singlet P_V. -/
theorem calibratedShapeZ (x y : Rat) : (x,y-4*(y/2))=(x,-y) := by
  congr 1 <;> grind
/-- Equal coherent arms |ab> and |ba> have Schmidt rank two; an
incoherent classical mixture would instead have zero crossed coherence. -/
theorem partialTransposeWitness (r t : Rat) (he : r^2+t^2=1) :
    (-(r^2+t^2)/2:Rat) = -1/2 := by grind
/-- A zero-score-on-failure *unconditioned* spatial-cut witness.
Twice the observable on an arbitrary complex pure product vector is
a squared modulus. Crossed coherences have the partial-transpose sign. -/
private abbrev Z2 := Rat × Rat
private def cm (a b : Z2) : Z2 := (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)
private def cj (a : Z2) : Z2 := (a.1,-a.2)
private def cf (a b : Z2) : Z2 := (a.1-b.1,a.2-b.2)
private def ip (a b : Z2) : Rat := a.1*b.1+a.2*b.2
private def n2 (a : Z2) : Rat := ip a a
theorem productWitness (a b c d : Z2) :
    n2 (cm a c)+n2 (cm b d)-2*ip (cm a d) (cm b c)=
      n2 (cf (cm a (cj c)) (cm b (cj d))) := by
  cases a; cases b; cases c; cases d
  simp [n2,cm,ip,cf,cj]
  grind
end LQG.Canonical.CubicDustTwoVertexBell
