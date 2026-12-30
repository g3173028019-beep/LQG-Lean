import Init.Grind

namespace LQG.Continuum.EPRLVacuumWaveDirichlet

/-! Direct kernel check of the curvature actually sampled by the seven
real spacetime points from a tracefree vacuum plane wave. The two incoming
columns are the two wave polarizations, not free boundary deficit parameters. -/
abbrev Point := Rat × Rat × Rat × Rat
def x : List Point :=
 [(0,0,0,0),(0,0,1,0),(0,0,0,1/4),
  (1/256,1,1/4,1/12),(1/256,-1,1/3,1/20),
  (-1/256,-1,2/3,1/8),(-1/256,1,3/4,1/14)]

def w : List (Nat × Nat × Rat) :=
 [(0,1,1678),(0,2,1211),(0,3,-1086),(0,4,-630),(0,5,-1086),(0,6,-630),
  (1,2,3397),(1,3,-2730),(1,4,-2310),(1,5,-2730),(1,6,-2310),
  (2,3,-1224),(2,4,-2100),(2,5,-1224),(2,6,-2100),
  (3,4,2520),(3,6,2520),(4,5,2520),(5,6,2520)]

def wt (f : Point → Point → Rat) : Rat :=
 ((w.map fun (i,j,h)=>h*f (x.getD i (0,0,0,0)) (x.getD j (0,0,0,0))).sum)/(-315/16)

def u (p : Point) := p.1-p.2.2.2
def xy (p : Point) : Rat × Rat := (p.2.1,p.2.2.1)
def profile (a b : Rat) (p q : Rat × Rat) :=
 a*(p.1*q.1-p.2*q.2)+b*(p.1*q.2+p.2*q.1)
def brink (a b : Rat) (i j : Point) :=
 (u i-u j)^2*(profile a b (xy i) (xy i)+profile a b (xy i) (xy j)+
               profile a b (xy j) (xy j))/3
def normcoord (a b : Rat) (i j : Point) :=
 let z := (u i*(xy j).1-u j*(xy i).1,u i*(xy j).2-u j*(xy i).2)
 profile a b z z/3

def alpha : Rat := 5541394529/1219276800
def beta : Rat := 24797/127008
theorem twoExactPolarizations : wt (brink 1 0)=alpha ∧ wt (normcoord 1 0)=alpha ∧
    wt (brink 0 1)=beta ∧ wt (normcoord 0 1)=beta := by decide +kernel
theorem twoAnglesIndependent :
  alpha^2+beta^2=30763721699852571841/1486635915018240000 ∧
  (20:Rat)<alpha^2+beta^2 := by decide +kernel

theorem oppositeReferences (D q r : Rat) :
  -D*(q+r)^2/2-(-D*(q-r)^2/2) = -2*D*q*r := by grind

end LQG.Continuum.EPRLVacuumWaveDirichlet
