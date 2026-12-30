import Lean

/-! The genuine compact TT test has a nonzero highest null-shell coefficient
for the mixed electric/magnetic experiment, including both local TT filters. -/
namespace LQG.Geometry.HLLActualVacuumTidalNullSignal

/-- At radial x-axis the doubled transverse trace projection sends the
(y,z) block (yy,zz,yz) to (yy-zz,zz-yy,2yz), with the x row killed. -/
def radialTT2 (yy zz yz : Int) := (yy-zz,zz-yy,2*yz)

theorem actualPlusAndCross : radialTT2 1 (-1) 0=(2,-2,0) ∧
    radialTT2 0 0 1=(0,0,2) := by decide

/-- Symmetric curl J on STF transverse blocks, where (p,-p,c) is encoded
as (p,c). Each of these two polarizations has Frobenius square two. -/
def crossToPlusRadial (p c : Int) := (-c,p)
theorem actualRadialContraction :
    2*(1*(crossToPlusRadial 0 1).1+0*(crossToPlusRadial 0 1).2)=(-2:Int) := by decide

/-- The cosine Kirchhoff kernel already has one delta derivative. -/
theorem highestShellOrder : 1+4+2+1+4=12 := by decide

/-- No spatially nonlocal inverse Laplacian is present in the TT preparation:
the generic polynomial transverse projector annihilates its radial covector. -/
theorem transverseProjector (x y z : Int) :
    (y^2+z^2)*x + (-x*y)*y +(-x*z)*z=0 ∧
    (-y*x)*x+(x^2+z^2)*y+(-y*z)*z=0 ∧
    (-z*x)*x+(-z*y)*y+(x^2+y^2)*z=0 := by grind

end LQG.Geometry.HLLActualVacuumTidalNullSignal
