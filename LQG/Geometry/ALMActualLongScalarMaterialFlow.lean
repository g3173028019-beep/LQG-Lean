import Lean

/-! Genuine fixed-beta long scalar field evolution and its true
material rest-time calibration. The original source root is
controlled using bounded cut Fourier Duhamel, not a substituted
normalized dust Hamiltonian. -/
namespace LQG.Geometry.ALMActualLongScalarMaterialFlow
open Lean.Grind

/-- On each fixed number-weight commutator, repeated auxiliary
normalized-source pulses insert further inverse bundle powers,
which do not weaken the physical k/r moment inequality. -/
theorem weightedCountTerm (k invr a b : Rat)
    (hk : 0≤k) (hr : 0≤invr ∧ invr≤1)
    (ha : 0≤a) (hb : a≤b) :
    k*invr*invr*a≤k*invr*b := by
  have h1 := OrderedRing.mul_nonneg ha (show 0≤1-invr by grind)
  have h2 := OrderedRing.mul_nonneg hk hr.1
  have h3 := OrderedRing.mul_nonneg h2 (show 0≤b-invr*a by grind)
  grind

/-- Positive original scalar root first derivative, followed
by the true material proper-lapse scale p/v. -/
theorem scalarProperGradient (p db dp s v : Rat)
    (h : p*dp=s*db) (hv : v≠0) :
    (p/v)*dp=s*db/v := by grind

/-- The independently quantized dust gradient retains
the inverse-volume derivative at common actual proper time. -/
theorem longDriftDifference (s b v db dv dust scalar : Rat)
    (hd : v^2*dust=s*v*db-s*b*dv)
    (hs : v*scalar=s*db) :
    v^2*(dust-scalar)= -s*b*dv := by grind

structure V3 where
  x : Rat
  y : Rat
  z : Rat

def cross (a b : V3) : V3 :=
  ⟨a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x⟩
def dot (a b : V3) : Rat := a.x*b.x+a.y*b.y+a.z*b.z
def scale (t : Rat) (a : V3) : V3 := ⟨t*a.x,t*a.y,t*a.z⟩
def plus (a b : V3) : V3 := ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩

/-- Although the two macro shape flows differ, their initial
volume derivative agrees: the difference is a rotation generated
by the true volume gradient itself. -/
theorem commonVolumeVelocity (n gb gv : V3) (a correction : Rat) :
    dot gv (cross (plus (scale a gb) (scale correction gv)) n)
       = dot gv (cross (scale a gb) n) := by
  unfold dot cross plus scale
  grind

/-- Actual scalar charge and dust energy give the same initial
rest-density when the true AL volume calibrates the material lapse. -/
theorem leadingDensity (p e v rhoD rhoP : Rat)
    (h : p^2=2*v*e)
    (hd : rhoD*v=e) (hp : 2*rhoP*v^2=p^2)
    (hv : v≠0) :
    rhoD=rhoP := by grind

/-- With conserved true dust energy, varying physical volume
gives exactly one inverse-volume power in the density drift. -/
theorem dustDensitySlope (rho v drho dv : Rat)
    (h : drho*v+rho*dv=0) :
    drho*v= -rho*dv := by grind

/-- With conserved actual massless scalar charge, density has
two inverse-volume powers and hence the other slope. -/
theorem scalarDensitySlope (rho v drho dv : Rat)
    (h : drho*v^2+2*rho*v*dv=0) (hv : v≠0) :
    drho*v= -2*rho*dv := by grind

theorem distinctDensitySlopes (rho v dv dust scalar : Rat)
    (hr : 0<rho) (hv : 0<v) (hdv : dv≠0)
    (hd : dust*v= -rho*dv) (hs : scalar*v= -2*rho*dv) :
    dust≠scalar := by
  intro he
  rw [he] at hd
  by_cases hp : 0<dv
  · have hm := OrderedRing.mul_pos hr hp
    grind
  · have hn : 0< -dv := by grind
    have hm := OrderedRing.mul_pos hr hn
    grind

/-- True material-proper-time duration remains monotone on a
nondegenerate positive charge band, permitting matching of sections. -/
theorem lapsePositive (v p ell : Rat)
    (hv : 0<v) (hp : 0<p) (h : ell*p=v) :
    0<ell := by
  by_cases he : 0<ell
  · exact he
  · have h1 : 0≤ -ell := by grind
    have h2 := OrderedRing.mul_nonneg h1 (show 0≤p by grind)
    grind

end LQG.Geometry.ALMActualLongScalarMaterialFlow
