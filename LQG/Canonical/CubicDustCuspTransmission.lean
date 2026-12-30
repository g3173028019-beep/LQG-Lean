import Std
namespace LQG.Canonical.CubicDustCuspTransmission

/-- A local four-dimensional slice can test two independent commuting
switch normals. The proof in the note works in arbitrary finite dimension. -/
structure PS where
  q : Rat
  p : Rat
  y : Rat
  k : Rat
  deriving DecidableEq

def skew (u v : PS) := u.q*v.p-u.p*v.q+u.y*v.k-u.k*v.y
def addRay (s : Rat) (u z : PS) : PS :=
  ⟨z.q+s*u.q,z.p+s*u.p,z.y+s*u.y,z.k+s*u.k⟩
def jump (a : Rat) (u z : PS) := addRay (a*skew u z) u z

theorem leftLinear (a : Rat) (u z w : PS) :
    skew (addRay a u z) w=skew z w+a*skew u w := by
  dsimp [skew,addRay]; grind
theorem rightLinear (a : Rat) (u z w : PS) :
    skew w (addRay a u z)=skew w z+a*skew w u := by
  dsimp [skew,addRay]; grind
theorem skewSwap (u z : PS) : skew z u= -skew u z := by
  dsimp [skew]; grind
theorem skid (u : PS) : skew u u=0 := by dsimp [skew]; grind

theorem transvection (a : Rat) (u z w : PS) :
    skew (jump a u z) (jump a u w) = skew z w := by
  unfold jump
  rw [leftLinear,rightLinear,rightLinear,skid,skewSwap u z]
  grind

/-- If the original clock Poisson bracket between the switching sites
vanishes at crossing, their linear saltation maps do not change each
other's normal, and their ordering makes no difference. -/
theorem unaffectedNormal (a : Rat) (u v z : PS) (h : skew u v=0) :
    skew u (jump a v z)=skew u z := by
  unfold jump; rw [rightLinear,h]; grind

theorem commutingJumps (a b : Rat) (u v z : PS) (h : skew u v=0) :
    jump a u (jump b v z) = jump b v (jump a u z) := by
  have h' : skew v u=0 := by rw [skewSwap u v,h]; grind
  change addRay (a*skew u (jump b v z)) u (jump b v z) =
    addRay (b*skew v (jump a u z)) v (jump a u z)
  rw [unaffectedNormal b u v z h,unaffectedNormal a v u z h']
  cases z; cases u; cases v
  simp only [jump,addRay]
  congr 1 <;> grind

#print axioms transvection
#print axioms commutingJumps
end LQG.Canonical.CubicDustCuspTransmission
