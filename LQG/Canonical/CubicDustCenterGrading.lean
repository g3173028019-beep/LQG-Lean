import Std
namespace LQG.Canonical.CubicDustCenterGrading
inductive Axis where | x | y | z deriving DecidableEq
structure Site where
  x : Bool
  y : Bool
  z : Bool
def step : Axis → Site → Site
  | .x,p => ⟨Bool.not p.x,p.y,p.z⟩
  | .y,p => ⟨p.x,Bool.not p.y,p.z⟩
  | .z,p => ⟨p.x,p.y,Bool.not p.z⟩
def link : Axis → Site → Bool
  | .x,_ => false
  | .y,p => p.x
  | .z,p => Bool.xor p.x p.y
def face (p : Site) (i j : Axis) : Bool :=
  Bool.xor (Bool.xor (link i p) (link j (step i p)))
    (Bool.xor (link i (step j p)) (link j p))
theorem all_faces (p : Site) (i j : Axis) (h : i ≠ j) : face p i j = true := by
  cases p with
  | mk a b c =>
    cases i <;> cases j <;> cases a <;> cases b <;> cases c <;> first | exact (h rfl).elim | rfl
theorem odd_refine (p m : Int) : (2*p+1)^2*m=m+2*(2*p*(p+1)*m) := by grind
theorem rad_sign (e l s v w d : Rat) :
  (-e+s*l+v*w)^2-(-d)^2=(e+(-s)*l+(-v)*w)^2-d^2 := by grind
theorem adm_sign (b t r : Rat) :
  (-r-b^2*t)+(1+b^2)*t=t-r ∧ -(-r-b^2*t)+(1+b^2)*t=r+(1+2*b^2)*t := by constructor <;> grind
theorem bk_defect (b c y : Rat) :
  (-(1+2*b^2))*c^2*y-c^2*y=(-2*(1+b^2))*c^2*y := by grind
theorem matched (r z : Rat) (hz : r*z=-(1+r)) :
  (1-r)*(-1)+(-1)*z+z*(1-r)=2*r ∧
  r*((1-r)*(-1)-(-1)*z-z*(1-r))=-(2*r) ∧
  r*(r*(1+z)-(-1+z))=1+r := by
  constructor
  · calc
      _ = r-1-r*z := by grind
      _ = _ := by rw [hz]; grind
  constructor
  · calc
      _ = r*(r-1+r*z) := by grind
      _ = _ := by rw [hz]; grind
  · calc
      _ = r*(r+1)+(r-1)*(r*z) := by grind
      _ = _ := by rw [hz]; grind
end LQG.Canonical.CubicDustCenterGrading
