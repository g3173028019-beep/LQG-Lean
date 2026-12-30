import Std

namespace LQG.Canonical.CubicDustStaticShapeFloquet

/-- A six-coefficient Taylor polynomial through total degree two in
the tracefree diagonal area and angle perturbations z,w. -/
structure Jet where
  c : Rat
  z : Rat
  w : Rat
  zz : Rat
  zw : Rat
  ww : Rat

def con (r : Rat) : Jet := ⟨r,0,0,0,0,0⟩
def scale (r : Rat) (u : Jet) : Jet :=
  ⟨r*u.c,r*u.z,r*u.w,r*u.zz,r*u.zw,r*u.ww⟩
def plus (u v : Jet) : Jet :=
  ⟨u.c+v.c,u.z+v.z,u.w+v.w,u.zz+v.zz,u.zw+v.zw,u.ww+v.ww⟩
def times (u v : Jet) : Jet :=
  ⟨u.c*v.c,u.z*v.c+u.c*v.z,u.w*v.c+u.c*v.w,
   u.zz*v.c+u.z*v.z+u.c*v.zz,
   u.zw*v.c+u.z*v.w+u.w*v.z+u.c*v.zw,
   u.ww*v.c+u.w*v.w+u.c*v.ww⟩

def areaAxis (a : Rat) : Jet := ⟨1,a,0,0,0,0⟩
def sinAxis (s c d : Rat) : Jet := ⟨s,0,c*d,0,0,-s*d*d/2⟩
def cosAxis (s c d : Rat) : Jet := ⟨c,0,-s*d,0,0,-c*d*d/2⟩

/-- Directional Lorentz leg from the volume bracket with the total
Euclidean functional; neighbor-direction cosines are both retained. -/
def leg (si cj ck : Jet) : Jet := scale (1/2) (times si (plus cj ck))

def pairEnergy (A B : Rat) (pi pj si sj ui uj : Jet) : Jet :=
  times (times pi pj) (plus (scale A (times ui uj)) (scale (-B) (times si sj)))

def localShape (A B s c lam : Rat) : Jet :=
  let p := areaAxis 1
  let q := areaAxis (-1)
  let r := con 1
  let u := sinAxis s c 1
  let v := sinAxis s c (-1)
  let t := sinAxis s c 0
  let i := cosAxis s c 1
  let j := cosAxis s c (-1)
  let k := cosAxis s c 0
  let du := leg u j k
  let dv := leg v i k
  let dt := leg t i j
  let sums := plus (pairEnergy A B p q u v du dv)
    (plus (pairEnergy A B q r v t dv dt) (pairEnergy A B r p t u dt du))
  let inverseV : Jet := ⟨1,0,0,1/2,0,0⟩
  let volume : Jet := ⟨1,0,0,-1/2,0,0⟩
  plus (scale (1/(3*B)) (times inverseV sums)) (scale (-lam) volume)

/-- All entries are computed from the cyclic Hamiltonian.  This
uses one ordinary regular elliptic-isotropic center, not the null
dust wall, with B=7/18, sin b=3/5, cos b=4/5 and cell radius 1. -/
def testJet := localShape (25/18) (7/18) (3/5) (4/5) (27/175)

theorem measuredCoefficients : testJet.c=54/175 ∧ testJet.z=0 ∧
    testJet.w=0 ∧ testJet.zz=27/175 ∧ testJet.zw=108/175 ∧
    testJet.ww = -627/700 := by decide +kernel

/-- General tracefree shape determinant.  The matrix is multiplied
by 48*A*B/x.  U=2*A*sin b*cos b at the static point. -/
theorem signedDeterminant (A U : Rat) (hU : U^2=2*A-1) :
    4*(-(16*A+1))-(6*U)^2 = -8*(17*A-4) := by
  have h : (6*U)^2=36*(U^2) := by grind
  rw [h,hU]
  grind

/-- At fixed physical volume, the energy above the isotropic cap
has the sign of this exact positive distortion numerator. -/
theorem fixedVolumeNumerator (t : Rat) :
    t*t+1-2*t=(t-1)^2 := by grind

end LQG.Canonical.CubicDustStaticShapeFloquet
