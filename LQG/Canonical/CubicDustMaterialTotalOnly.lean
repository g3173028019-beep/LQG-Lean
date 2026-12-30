import Std

namespace LQG.Canonical.CubicDustMaterialTotalOnly

structure Pt where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, BEq

def hop (p : Pt) (j : Nat) (s : Int) : Pt :=
  if j=0 then ⟨p.x+s,p.y,p.z⟩ else
  if j=1 then ⟨p.x,p.y+s,p.z⟩ else ⟨p.x,p.y,p.z+s⟩

structure Edge where
  pos : Pt
  axis : Nat
  sign : Int

def edge (pos : Pt) (j : Nat) (step wt : Int) : Edge :=
  ⟨if step=1 then pos else hop pos j step,j,wt*step⟩

def loop4 (p : Pt) (i : Nat) (s t : Int) : List Edge :=
  let j := (i+1)%3
  let k := (i+2)%3
  let p1 := hop p j s
  let p2 := hop p1 k t
  let p3 := hop p2 j (-s)
  [edge p j s (s*t),edge p1 k t (s*t),
   edge p2 j (-s) (s*t),edge p3 k (-t) (s*t)]

def clover (p : Pt) (i : Nat) : List Edge :=
  ([-1,1] : List Int).flatMap fun s =>
    ([-1,1] : List Int).flatMap fun t => loop4 p i s t

structure Field where
  pos : Pt
  row : Nat
  comp : Nat
  wt : Int

/-- In the x,z response the two positive adjacent x-link flux
variations give an off-diagonal centred coframe with denominator 4. -/
def U : List Field :=
  [⟨⟨-1,0,0⟩,2,0,-1⟩,⟨⟨0,0,0⟩,2,0,-2⟩,⟨⟨1,0,0⟩,2,0,-1⟩]

/-- The full scalar angular derivative on every signed clover edge.
Each entry is off diagonal (edge direction differs from face normal), so
the true cofactor is minus the transpose and the two ends contribute
with the same sign. The denominator is 16. -/
def D (p : Pt) : List Field :=
  (List.range 3).flatMap fun i => (clover p i).flatMap fun e =>
    [⟨e.pos,i,e.axis,-e.sign⟩,⟨hop e.pos e.axis 1,i,e.axis,-e.sign⟩]

def readEnds (b : List Field) (e : Edge) (k : Nat) : Int :=
  let target := hop e.pos e.axis 1
  (b.map fun y =>
    if y.row=e.axis ∧ y.comp=k ∧ (y.pos=e.pos ∨ y.pos=target)
    then y.wt else 0).sum

/-- Full bare flat K' Hessian pairing: 4 from U, 16 from D, 8 from
the signed angular word, 4 from the volume-flow edge average. -/
def bil (a b : List Field) : Int :=
  -(a.map fun x => (clover x.pos x.row).map (fun e =>
    x.wt*e.sign*readEnds b e x.comp) |>.sum).sum

def coeff2048 (p : Pt) : Int := bil U (D p) + bil (D p) U

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem actualFourWords :
    coeff2048 ⟨1,0,1⟩=20 ∧ coeff2048 ⟨-1,0,-1⟩=20 ∧
    coeff2048 ⟨1,1,1⟩=5 ∧ coeff2048 ⟨-1,-1,-1⟩=5 := by decide

/-- In a periodic lift, the two genuine displacements differ by exactly
one y-link; proper cubic rotations supply the other two unit steps. -/
theorem unitStep {α : Type} (f : Int → Int → Int → α)
    (face : ∀ x y z, f (x+1) y (z+1)=f x y z)
    (body : ∀ x y z, f (x+1) (y+1) (z+1)=f x y z)
    (x y z : Int) : f x (y+1) z=f x y z :=
  (face x (y+1) z).symm.trans (body x y z)

theorem simultaneousClockPowers (h₀ h T t n u : Rat)
    (normal : h₀*T=n*t*u) (converted : h=u*u/h₀) (hh : h₀≠0) :
    h₀*h=u*u := by grind

end LQG.Canonical.CubicDustMaterialTotalOnly
