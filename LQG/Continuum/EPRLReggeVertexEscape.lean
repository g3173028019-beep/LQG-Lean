import Init.Grind

/-! The first original simplex [A,B,C,V,W] of the near-null Regge
star distinguishes seven physically large triangles from three small ones.
Its flattened A-opposite tetrahedron has four large aligned face spins. -/
namespace LQG.Continuum.EPRLReggeVertexEscape

abbrev Pt := Rat × Rat
def p : List Pt := [(0,0),(0,1),(0,0),(1,1/4),(-1,1/3)]
def dbl (a b c : Pt) := (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)
def projectedFaces (xs : List Pt) := Id.run do
 let mut out : List Rat := []
 for i in [:xs.length] do
  for j in [i+1:xs.length] do
   for k in [j+1:xs.length] do
    out:=out++[dbl (xs[i]!) (xs[j]!) (xs[k]!)]
 return out

theorem actual_large_and_small_faces :
 projectedFaces p=[0,-1,1,0,0,7/12,1,-1,-17/12,7/12] ∧
 ((projectedFaces p).filter (fun x=>x != 0)).length=7 := by decide +kernel

def sqSinhSlope (v : Rat) := v^2/(1-v^2)
def twiceExp (v : Rat) := (1+v)/(1-v)
theorem original_chart_factors :
 sqSinhSlope (15/256)=225/65311 ∧ twiceExp (-15/424)=409/439 ∧
 twiceExp (15/256)=271/241 ∧
 1+(1+(4/3:Rat)^2)*sqSinhSlope (15/256)=65936/65311 := by decide +kernel

theorem actual_K5_rescaled_modulus_squared :
 ((6/5:Rat)^8*(439/409)^4*(271/241)*(65311/65936)^3)=
 76337752124643338034185665761/12239990844199820838256250000 := by decide +kernel

theorem original_shell_power :
 (3:Nat)*11+1=34 ∧ (4:Nat)-2=2 := by decide +kernel
#print axioms actual_large_and_small_faces
#print axioms actual_K5_rescaled_modulus_squared
end LQG.Continuum.EPRLReggeVertexEscape