import Std

namespace LQG.Canonical.CubicDustRegularClockBand

/- Actual h=(3-e_i)/sqrt(10) at the positive-mass static turn. The
velocity numerator on its own axial angle is (1+3 e_i)/2sqrt(10).
A four-link velocity below has common denominator 200. -/
structure Q where
  w : Int
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

def add (a b : Q) : Q :=
  ⟨a.w+b.w,a.x+b.x,a.y+b.y,a.z+b.z⟩

def scale (t : Int) (a : Q) : Q :=
  ⟨t*a.w,t*a.x,t*a.y,t*a.z⟩

def mul (a b : Q) : Q :=
  ⟨a.w*b.w-a.x*b.x-a.y*b.y-a.z*b.z,
   a.w*b.x+b.w*a.x+a.y*b.z-a.z*b.y,
   a.w*b.y+b.w*a.y+a.z*b.x-a.x*b.z,
   a.w*b.z+b.w*a.z+a.x*b.y-a.y*b.x⟩

def axisQ (ax : Nat) (w t : Int) : Q :=
  if ax=0 then ⟨w,t,0,0⟩ else if ax=1 then ⟨w,0,t,0⟩ else ⟨w,0,0,t⟩

structure Jet where
  val : Q
  vel : Q
  deriving DecidableEq

def times (a b : Jet) : Jet :=
  ⟨mul a.val b.val, add (mul a.vel b.val) (mul a.val b.vel)⟩

def advance (x : Int) (ax : Nat) (sg : Int) : Int :=
  if ax=0 then x+sg else x

/-- Vary only y-link angles by a pulse in their source x coordinate.
Each reverse leg uses the original, correctly based y-link. -/
def link (f : Int → Int) (x : Int) (ax : Nat) (sg : Int) : Jet :=
  let src := if sg=1 then x else advance x ax sg
  let amp := if ax=1 then f src else 0
  ⟨axisQ ax 3 (-sg), axisQ ax amp (3*amp*sg)⟩

def loop (f : Int → Int) (i j : Nat) (s t : Int) : Jet :=
  let x₁ := advance 0 i s
  let x₂ := advance x₁ j t
  let x₃ := advance x₂ i (-s)
  times (times (times (link f 0 i s) (link f x₁ j t))
    (link f x₂ i (-s))) (link f x₃ j (-t))

def projected (q : Q) (k : Nat) : Q :=
  if k=0 then ⟨0,0,q.z,-q.y⟩
  else if k=1 then ⟨0,-q.z,0,q.x⟩
  else ⟨0,q.y,-q.x,0⟩

def square (f : Int → Int) (i j k : Nat) (s t : Int) : Q :=
  scale (s*t) (projected (loop f i j s t).vel k)

def plane (f : Int → Int) (i j k : Nat) : Q :=
  add (add (square f i j k 1 1) (square f i j k 1 (-1)))
      (add (square f i j k (-1) 1) (square f i j k (-1) (-1)))

def vectorSum (f : Int → Int) : Q :=
  add (add (plane f 0 1 2) (plane f 1 2 0)) (plane f 2 0 1)

def atSite (site x : Int) : Int := if x=site then 1 else 0

/- All twelve genuine original signed plaquettes, no continuum stencil.
Nonzero Fourier response 328/200=41/25 at k=(pi/2,0,0). -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem nonzeroClockBand :
    vectorSum (fun x => atSite 1 x - atSite (-1) x)=⟨0,328,0,0⟩ := by
  decide +kernel

theorem physicallyNormalized :
    (328/200 : Rat)=41/25 ∧ (41/25 : Rat)≠0 ∧ (41/25 : Rat)^2=1681/625 := by decide +kernel

end LQG.Canonical.CubicDustRegularClockBand
