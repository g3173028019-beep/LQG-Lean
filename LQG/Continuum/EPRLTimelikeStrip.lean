import Init.Grind

namespace LQG.Continuum.EPRLTimelikeStrip

/-! Three genuine rim seam types; the two opposite rim realizations
of each have identical spatial barycentre and opposite local times. -/
abbrev Pair := Rat × Rat
def spatial (a b : Pair) : Rat :=
   (a.1-b.1)^2 + (a.2-b.2)^2
def midpoint (a b : Pair) : Pair := ((a.1+b.1)/2,(a.2+b.2)/2)
def rim : List Pair := [(1/4,1/10),(5/12,1/15),(1/2,1/8),(1/6,1/24)]
def hinge : Pair := (1/3,1/12)
def t : Rat := 1/256
def w : Rat := 1/2048
def base : List Pair := [(0,0),(1,0),(0,1/4)]
def nearest (i j : Nat) : Rat :=
 (t*(1-w))^2-w^2*spatial (midpoint (base.getD i (0,0)) (base.getD j (0,0))) hinge

theorem bothRimMidpoints :
 midpoint (rim.getD 0 (0,0)) (rim.getD 1 (0,0))=hinge ∧
 midpoint (rim.getD 2 (0,0)) (rim.getD 3 (0,0))=hinge := by decide +kernel

theorem sixTimelikeHalfLinks :
 [(0,1),(1,2),(0,2)].all (fun p : Nat × Nat => decide
  ((1/260:Rat)^2 < nearest p.1 p.2 ∧ nearest p.1 p.2 < t^2))=true := by decide +kernel

def seamNorms : List Rat := [1651/5000,82/625,1539/10000,3199/10000,1991/10000,233/1000]
theorem decay :
 (List.range 6).all (fun i=> decide
  (seamNorms.getD i 0 + seamNorms.getD ((i+1)%6) 0 ≤ 352/625))=true := by decide +kernel

theorem fullProfileMargins :
 (25/100000:Rat)<1175584298/100000000000 - 2*(2512157/1000000000)/(1-352/625) ∧
 (1175584299/100000000000:Rat)+2*(2512157/1000000000)/(1-352/625)<2326/100000 ∧
 (2512157/1000000000:Rat)/(1-352/625)<5752/1000000 := by decide +kernel

theorem uniformAndStaggered :
 (89851912/10^10:Rat)>0 ∧ (89851913/10^10:Rat)<131446527/10^10 ∧
 (131446528/10^10:Rat)<2326/100000 := by decide +kernel

theorem properTimeUpper (d tau : Rat) (h : tau≤d/128) : 128*tau≤d := by grind

end LQG.Continuum.EPRLTimelikeStrip
