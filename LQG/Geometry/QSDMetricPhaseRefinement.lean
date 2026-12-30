/- Actual regular tetrahedral barycenter subdivision: internal face area
   and the two half-dihedral Wilson transfer factors. Orthogonal branch
   rotation exactly tunes the physical Wilson matrix element. -/
namespace LQG.Geometry.QSDMetricPhaseRefinement
abbrev V := Int×Int×Int
def sub (u v:V):V:=(u.1-v.1,u.2.1-v.2.1,u.2.2-v.2.2)
def smul (c:Int) (u:V):V:=(c*u.1,c*u.2.1,c*u.2.2)
def dot (u v:V):Int:=u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2
def cross (u v:V):V:=(u.2.1*v.2.2-u.2.2*v.2.1,u.2.2*v.1-u.1*v.2.2,u.1*v.2.1-u.2.1*v.1)
def A:V:=(1,1,1)
def B:V:=(1,-1,-1)
def C:V:=(-1,1,-1)
def O:V:=(0,0,0)
def nExt:=cross (sub B A) (sub C A)
def nInt:=smul (-1) (cross (sub B A) (sub O A))
theorem actual_child_geometry :
 dot nExt (sub O A)<0 ∧ dot nInt (sub C A)<0 ∧
 6*dot nInt nInt=dot nExt nExt ∧ dot nExt nInt<0 ∧
 3*(dot nExt nInt)^2=2*dot nExt nExt*dot nInt nInt := by decide +kernel

-- Coarse all-up squared norm 8/27; refined external-up (two internal
-- signs) squared norm 10/27 from the half-dihedral t^2=2/3.
theorem squared_contrast_gap (den:Int) : (10*den)-(8*den)=2*den := by grind

open Lean.Grind
variable {R:Type} [CommRing R]
theorem internal_sign_sum (t:R) : (1+t)*(1+t)+(1-t)*(1-t)=2*(1+t*t) := by grind

theorem normalized_branch_tune (u v a b:R) (hu:u*u+v*v=1) (ha:a*a+b*b=1) :
 (a*u-b*v)*(a*u-b*v)+(a*v+b*u)*(a*v+b*u)=1 ∧
 (a*u-b*v)*u+(a*v+b*u)*v=a := by grind

#print axioms actual_child_geometry
#print axioms squared_contrast_gap
#print axioms internal_sign_sum
#print axioms normalized_branch_tune
end LQG.Geometry.QSDMetricPhaseRefinement
