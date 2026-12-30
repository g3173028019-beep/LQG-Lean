import Std
namespace LQG.Canonical.CubicDustTiltVacuum
theorem rotating_current (J c s : Rat) (h : c^2+s^2=1) :
    (-J*c)^2+(J*s)^2=J^2 := by
  calc
    _=J^2*(c^2+s^2) := by grind
    _=_ := by rw [h]; grind
/-- Exact inverse on an oriented rotation plane (half-scaled). -/
theorem plane_inverse (c s t x y : Rat) (h1 : (1-c)*t=s) (h2 : s*t=1+c) :
    (1-c)*(x-t*y)+s*(t*x+y)=2*x ∧ -s*(x-t*y)+(1-c)*(t*x+y)=2*y := by
  constructor
  · calc
      _=((1-c)+s*t)*x+(s-(1-c)*t)*y := by grind
      _=_ := by rw [h1,h2]; grind
  · calc
      _=((1-c)*t-s)*x+((1-c)+s*t)*y := by grind
      _=_ := by rw [h1,h2]; grind
structure Site where
  w : Rat
  b : Rat
def mass : List Site → Rat | [] => 0 | v::vs => v.w+mass vs
def normal : List Site → Rat | [] => 0 | v::vs => v.w*v.b+normal vs
def tilt : List Site → Rat | [] => 0 | v::vs => v.w*v.b^2+tilt vs
def off (b : Rat) : List Site → Rat | [] => 0 | v::vs => v.w*(b-v.b)^2+off b vs
def pairs : List Site → Rat | [] => 0 | v::vs => v.w*off v.b vs+pairs vs
theorem offsets (b : Rat) (vs : List Site) :
    off b vs=mass vs*b^2-2*b*normal vs+tilt vs := by
  induction vs with
  | nil => simp [off,mass,normal,tilt] <;> grind
  | cons v vs ih => simp only [off,mass,normal,tilt]; rw [ih]; grind
/-- Exact finite positive sum-of-squares deficit for mass versus normal energy. -/
theorem boost_gap (vs : List Site) : mass vs*tilt vs-(normal vs)^2=pairs vs := by
  induction vs with
  | nil => simp [mass,tilt,normal,pairs] <;> grind
  | cons v vs ih =>
    calc
      _=v.w*(mass vs*v.b^2-2*v.b*normal vs+tilt vs)+(mass vs*tilt vs-(normal vs)^2) := by
        simp only [mass,tilt,normal]; grind
      _=_ := by simp only [pairs]; rw [offsets v.b vs,ih]
end LQG.Canonical.CubicDustTiltVacuum
