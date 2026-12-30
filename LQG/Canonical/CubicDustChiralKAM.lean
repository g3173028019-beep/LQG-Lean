import Std

namespace LQG.Canonical.CubicDustChiralKAM

/-- Exponents of (a,abar,b,bbar) and real coefficient after choosing
circular variables, with the actual reflection-invariant cubic axis. -/
structure Term where
  pa : Nat
  qa : Nat
  pb : Nat
  qb : Nat
  val : Rat

def cub : List Term :=
  [⟨3,0,0,0,1/2⟩,⟨2,0,0,1,3/2⟩,⟨1,0,0,2,3/2⟩,⟨0,0,0,3,1/2⟩,
   ⟨0,3,0,0,1/2⟩,⟨0,2,1,0,3/2⟩,⟨0,1,2,0,3/2⟩,⟨0,0,3,0,1/2⟩]

def grade (u : Term) : Rat :=
  (u.pa : Rat)+(u.pb : Rat)-(u.qa : Rat)-(u.qb : Rat)

/-- Real coefficient of an ordered pair in (1/2){H3,chi3} after the
oscillator frequency has been divided out. Positive target exponents
are selected before differentiating, avoiding truncated Nat subtraction. -/
def contribution (t u : Term) (i j : Nat) : Rat :=
  let aa : Rat := if t.pa+u.pa == i+1 && t.qa+u.qa == i+1 &&
      t.pb+u.pb == j && t.qb+u.qb == j then
      (t.pa : Rat)*(u.qa : Rat)-(t.qa : Rat)*(u.pa : Rat)
    else 0
  let bb : Rat := if t.pa+u.pa == i && t.qa+u.qa == i &&
      t.pb+u.pb == j+1 && t.qb+u.qb == j+1 then
      (t.pb : Rat)*(u.qb : Rat)-(t.qb : Rat)*(u.pb : Rat)
    else 0
  t.val*u.val*(aa+bb)/(2*grade u)

def quartic (i j : Nat) : Rat :=
  cub.foldl (fun x t => x + cub.foldl (fun y u => y + contribution t u i j) 0) 0

set_option maxRecDepth 24000 in
theorem trueCubicProjection :
    quartic 2 0=3/2 ∧ quartic 1 1= -18 ∧ quartic 0 2=3/2 := by
  decide +kernel

/-- These are the two torsion eigenvalues of the mapped *actual*
quartic potential plus the complete cubic homological correction. -/
theorem twistRatio (d r : Rat) :
    2*(d+3*r/2)+(4*d-18*r)=6*d-15*r ∧
    2*(d+3*r/2)-(4*d-18*r)= -2*d+21*r := by
  constructor <;> grind

theorem nondegenerateTwist (d r : Rat) (hd : d<0) (hr : 0<r) :
    6*d-15*r<0 ∧ 0< -2*d+21*r := by
  constructor <;> grind

end LQG.Canonical.CubicDustChiralKAM
