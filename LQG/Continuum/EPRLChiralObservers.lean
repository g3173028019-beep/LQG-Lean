import Init.Grind

namespace LQG.Continuum.EPRLChiralObservers

/-! Reproduce the SO(3) averaged mixed electric/magnetic contraction of
a physically sheared antipodal 16-cell, directly from its spacetime rods. -/
abbrev V := Rat × Rat × Rat
abbrev Rod := Rat × V
def dot (u v : V) : Rat := u.1*v.1 + u.2.1*v.2.1 + u.2.2*v.2.2
def cross (u v : V) : V :=
  (u.2.1*v.2.2-u.2.2*v.2.1, u.2.2*v.1-u.1*v.2.2, u.1*v.2.1-u.2.1*v.1)
def timeLeg (p q : Rod) : V :=
  (p.1*q.2.1-q.1*p.2.1, p.1*q.2.2.1-q.1*p.2.2.1, p.1*q.2.2.2-q.1*p.2.2.2)
def rods (i : Nat) : Rod := match i with
  | 0 => (0,1,0,0)
  | 1 => (0,1/64,1,0)
  | 2 => (0,0,0,1)
  | _ => (1/256,-1/8,-1/4,-1/2)

abbrev Face := Nat × Nat
def x (p : Face) : V := timeLeg (rods p.1) (rods p.2)
def y (p : Face) : V := cross (rods p.1).2 (rods p.2).2
def eb (p q : Face) : Rat :=
 (-2/9)*(dot (y p) (x q)*dot (y p) (y q)-dot (x p) (x q)*dot (x p) (y q))
def stress (i : Bool) : List (Rat × Face) := if i then
  [(1,0,2),(1,1,3),(-1,0,3),(-1,1,2)]
 else [(1,0,1),(1,2,3),(-1,0,3),(-1,1,2)]
def mixed (i j : Bool) : Rat :=
 ((stress i).map (fun a => ((stress j).map (fun b => a.1*b.1*eb a.2 b.2)).sum)).sum

theorem simpleBivectors :
 [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)].all
   (fun f => decide (dot (x f) (y f) = 0)) = true := by decide +kernel

theorem fromActualRods :
 mixed false false = -1/147456 ∧
 mixed false true + mixed true false = -2/147456 ∧ mixed true true = 0 :=
 by decide +kernel

def db : List (Rat × Rat) :=
 [16346574/10000000,16346575/10000000].flatMap fun a =>
 [-7417836/10000000,-7417835/10000000].map fun b => (a,b)
def parityCoefficient (d : Rat × Rat) : Rat := -(d.1+2*d.2)/737280

theorem coefficientNonzero :
 db.all (fun d => decide (-204930/1000000000000 < parityCoefficient d ∧
                         parityCoefficient d < -204929/1000000000000)) = true :=
 by decide +kernel

theorem invariantReadout (p q even odd eb : Rat)
 (hp : p=even+odd*eb) (hq : q=even-odd*eb) : p-q=2*odd*eb := by grind

end LQG.Continuum.EPRLChiralObservers
