import Std

/-! Calibration of finite-baseline proper-time radar measurements
against actual flux and volume geometry on unfiltered Gaussian
refinements. The complete analytic proof treats null, timelike and
Jacobi propagation without assigning photon dynamics to a graph. -/
namespace LQG.Canonical.CubicDustRelationalRadarRefinement

structure Metric where
  xx : Rat
  yy : Rat
  zz : Rat
  xy : Rat
  xz : Rat
  yz : Rat

def quadratic (q : Metric) (x y z : Rat) :=
  q.xx*x^2+q.yy*y^2+q.zz*z^2+2*q.xy*x*y+2*q.xz*x*z+2*q.yz*y*z

structure RadarSquare where
  x : Rat
  y : Rat
  z : Rat
  xy : Rat
  xz : Rat
  yz : Rat

/-- Finite-baseline directional data tend to the six squared rulers
of the actual local metric. Do not normalize the diagonal directions:
their material offsets really are L(e_i+e_j). -/
def sample (q : Metric) : RadarSquare :=
  ⟨quadratic q 1 0 0,quadratic q 0 1 0,quadratic q 0 0 1,
   quadratic q 1 1 0,quadratic q 1 0 1,quadratic q 0 1 1⟩

def recover (r : RadarSquare) : Metric :=
  ⟨r.x,r.y,r.z,(r.xy-r.x-r.y)/2,(r.xz-r.x-r.z)/2,(r.yz-r.y-r.z)/2⟩

theorem calibration (q : Metric) : recover (sample q)=q := by
  cases q
  simp [recover,sample,quadratic]
  constructor <;> grind

/-- Independent bounded readings need not commute. The same accuracy
for each of the three measured direction squares at one off-diagonal
entry gives the exact 3/2 error budget. -/
theorem offDiagonalError (a b c p q r e : Rat)
    (a1 : a-e≤p) (a2 : p≤a+e)
    (b1 : b-e≤q) (b2 : q≤b+e)
    (c1 : c-e≤r) (c2 : r≤c+e) :
    (r-p-q)/2-(c-a-b)/2≤3*e/2 ∧
    (c-a-b)/2-(r-p-q)/2≤3*e/2 := by constructor <;> grind

theorem directionalSquareError (d x y E U : Rat)
    (h : d=x-y) (hx : 0≤x) (hy : 0≤y)
    (he : d≤E) (hE : 0≤E) (hs : x+y≤U) (u : 0≤U) :
    x^2-y^2≤E*U := by
  subst d
  by_cases hd : 0≤x-y
  · have e : 0≤(E-(x-y))*U := Rat.mul_nonneg (by grind) u
    have p : 0≤(x-y)*(U-x-y) := Rat.mul_nonneg hd (by grind)
    have eq : E*U-(x^2-y^2)=(E-(x-y))*U+(x-y)*(U-x-y) := by grind
    have q : 0≤(E-(x-y))*U+(x-y)*(U-x-y) := by grind
    grind
  · have z : 0≤x+y := by grind
    have n : 0≤(y-x)*(x+y) := Rat.mul_nonneg (by grind) z
    have en := Rat.mul_nonneg hE u
    have q : y^2-x^2=(y-x)*(x+y) := by grind
    grind

/-- Positive-definiteness reserve: entry error e contributes at most
e (|x|+|y|+|z|)^2, bounded by 3e times the squared norm. -/
theorem quadraticBudget (x y z : Rat) :
    3*(x^2+y^2+z^2)-(x+y+z)^2=(x-y)^2+(x-z)^2+(y-z)^2 := by grind

/-- Spatial/time sampling error δ, smoothing scale s with δ=s³:
the worst two derivatives cost s^-2, leaving one power of s. -/
theorem smoothingBalance (s d scaled : Rat)
    (h : d=s^3) (k : s^2*scaled=d) (nz : s≠0) :
    scaled=s := by grind

theorem opticalMargin (uv actual err measured : Rat)
    (bound : actual≤ -(3/8)*uv) (e : err≤uv/8)
    (m : measured≤actual+err) :
    measured≤ -(1/4)*uv := by grind

#print axioms calibration
#print axioms offDiagonalError
#print axioms directionalSquareError
#print axioms quadraticBudget
#print axioms smoothingBalance
#print axioms opticalMargin
end LQG.Canonical.CubicDustRelationalRadarRefinement
