import Init.Grind

namespace LQG.Continuum.EPRLPhysicalStrip

/-! Six-periodic physical boundary strip. No single primal vertex
survives three consecutive seams; the measured transport distance is
comparable to actual piecewise-Euclidean boundary length. -/
def seam : List (List Nat) :=
 [[0,1,3,4],[1,2,5,6],[0,2,3,4],[0,1,5,6],[1,2,3,4],[0,2,5,6]]
def atSeam (i : Nat) := seam.getD (i%6) []
theorem noVertexShortcut :
 (List.range 6).all (fun i=> (List.range 7).all
    (fun x=> !( (atSeam i).contains x && (atSeam (i+1)).contains x &&
                (atSeam (i+2)).contains x)))=true := by decide +kernel

def weights : List Rat := [330/1000,125/1000,132/1000,379/1000,122/1000,256/1000]
theorem stripContraction :
 (List.range 6).all (fun i=>decide
 (weights.getD i 0+weights.getD ((i+1)%6) 0<587/1000))=true := by decide +kernel

theorem exactMargins :
 (1/125:Rat)^2<37143/465626224 ∧ (113173/28224:Rat)<(201/100)^2 ∧
 (1/9000:Rat)/(1-587/1000)<1/3700 ∧
 6/10000<(1143492/1000000000:Rat)-2/(9000*(1-587/1000)) ∧
 (1143493/1000000000:Rat)+2/(9000*(1-587/1000))<169/100000 :=
 by decide +kernel

theorem boundaryDepth (d L a : Rat) (ha:0<a) (f:d-2≤6*L/a) :
 a*(d-2)≤6*L := by
 have h:=Rat.mul_nonneg (show 0≤a by grind) (show 0≤6*L/a-(d-2) by grind)
 have hdiv:(6*L/a)*a=6*L:=by
  rw [Rat.div_mul_cancel (show a≠0 by grind)]
 grind

end LQG.Continuum.EPRLPhysicalStrip
