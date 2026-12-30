import Std
namespace LQG.Canonical.CubicDustLambdaShell
structure Row where
  cx : Rat
  vx : Rat
  dx : Rat
  cy : Rat
  vy : Rat
  dy : Rat
def S (f : Row → Rat) : List Row → Rat
  | [] => 0
  | p::ps => f p + S f ps
def poly (a b v l : Rat) := a+l*b+l^2*v
theorem gram (l k : Rat) (rs : List Row) :
    S (fun p => (p.cx+l*p.vx)*(p.cy+l*p.vy)-k*p.dx*p.dy) rs =
    poly (S (fun p => p.cx*p.cy-k*p.dx*p.dy) rs)
      (S (fun p => p.cx*p.vy+p.vx*p.cy) rs) (S (fun p => p.vx*p.vy) rs) l := by
  induction rs with
  | nil => simp [S,poly] <;> grind
  | cons p rs ih => simp only [S]; unfold poly at ih ⊢; grind
theorem threeSettings (a b v l : Rat) :
    3*poly a b v l-3*poly a b v (2*l)+poly a b v (3*l)=a ∧
    -5*poly a b v l+8*poly a b v (2*l)-3*poly a b v (3*l)=2*l*b ∧
    poly a b v l-2*poly a b v (2*l)+poly a b v (3*l)=2*l^2*v := by
  unfold poly; constructor; · grind
  constructor <;> grind
theorem FRW (v u w : Rat) (hv:v*(1+u^2)=1) (hw:w= -u*v) : w^2=v*(1-v) := by
  rw [hw]
  calc
    _ = v*(v*(1+u^2)-v) := by grind
    _ = _ := by rw [hv]
theorem contrast (v m : Rat) (hv:2*v=1) (hm:m*(1+v)=v) : 3*m=1 := by grind
end LQG.Canonical.CubicDustLambdaShell
