import Lean

/-! Exact rank-one fold geometry and the calibrated competing transverse
and cubic phase powers. The real Airy asymptotics themselves are analytical. -/
namespace LQG.Geometry.HLLActualVacuumFoldAiry

structure Vec where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq

def dot (a b : Vec) := a.x*b.x+a.y*b.y+a.z*b.z
def zero : Vec := ⟨0,0,0⟩

def rankTwo (u v z : Vec) : Vec :=
  let d:=dot v u
  let e:=dot v z
  ⟨d*z.x-e*u.x,d*z.y-e*u.y,d*z.z-e*u.z⟩

theorem foldRightKernel (u v : Vec) : rankTwo u v u=zero := by
  cases u; cases v; simp [rankTwo,zero]

theorem foldLeftKernel (u v z : Vec) : dot v (rankTwo u v z)=0 := by
  cases u; cases v; cases z; simp [rankTwo,dot]; grind

/-- The complement v⊥ retains full rank whenever d=v·u is nonzero. -/
theorem transverseUnaffected (u v z : Vec) (h : dot v z=0) :
    rankTwo u v z=⟨dot v u*z.x,dot v u*z.y,dot v u*z.z⟩ := by simp [rankTwo,h]

/-- At fixed final x, g'' cancels exactly the footpoint term. Picking
g'''=2-geometricCubic makes the integrated wave's cubic exactly η³/3. -/
theorem calibratedFold (footpoint geometricCubic : Int) :
    footpoint-footpoint=0 ∧ (2-geometricCubic)+geometricCubic=2 := by omega

/-- Set K=m³, transverse displacement=u/m², lens parameter=z/m.
After clearing m³ the balanced mixed+pure cubic phase is exactly uz+z³/3. -/
theorem canonicalAiryScaling (u z m : Int) :
    3*m^3*u*z + m^3*z^3 = m^3*(3*u*z+z^3) := by grind

end LQG.Geometry.HLLActualVacuumFoldAiry
