import LQG.SpinFoam.MelonRelativeCharacterChart

namespace LQG.SpinFoam.FlatComplexVolume
open Lean.Grind LQG.SpinFoam.ClosedTransport
variable {K : Type} [Field K]
def dv (u v : TraceVec K) : TraceVec K := ⟨u.x-v.x,u.y-v.y,u.z-v.z⟩
def sq (v : TraceVec K) := traceDot v v
def fromLengths (a b c ab ac bc : K) : TraceMat3 K :=
  ⟨2*a,a+b-ab,a+c-ac,a+b-ab,2*b,b+c-bc,a+c-ac,b+c-bc,2*c⟩

theorem doubled_gram_of_six_squares (p q r : TraceVec K) :
    fromLengths (sq p) (sq q) (sq r) (sq (dv p q)) (sq (dv p r)) (sq (dv q r))=
    mat3Scale 2 (mat3Gram (traceColumns p q r)) := by
  apply mat3_ext <;> simp only [fromLengths,sq,dv,traceDot,mat3Scale,mat3Gram,mat3Mul,mat3Transpose,traceColumns] <;> grind only

theorem squared_complex_volume (p q r : TraceVec K) :
    mat3Det (fromLengths (sq p) (sq q) (sq r) (sq (dv p q)) (sq (dv p r)) (sq (dv q r)))=
    8*(mat3Det (traceColumns p q r))^2 := by
  rw [doubled_gram_of_six_squares,mat3_det_scale,mat3Gram,mat3_det_product,mat3_det_transpose]
  grind only

def wedge (u v : K×K) := u.1*v.2-u.2*v.1
def lift (p : K×K) (h : K) : TraceVec K := ⟨p.1,p.2,h⟩
def vol (p q r : K×K) (a b c : K) := mat3Det (traceColumns (lift p a) (lift q b) (lift r c))
theorem planar_volume_jet (p q r : K×K) (a b c : K) :
    vol p q r a b c=a*wedge q r+b*wedge r p+c*wedge p q := by
  simp only [vol,mat3Det,traceColumns,lift,wedge]; grind only

def pscale (a : K) (v : K×K) : K×K := (a*v.1,a*v.2)
/-- The representative W23 is based at b2=t l_r r; W31 at b3=−t l_q q; W12 at b1=0. -/
theorem boost_redraw_jet (p q r : K×K) (t lr lq : K) :
    vol p q r (wedge (pscale (t*lr) r) p) (wedge (pscale (-t*lq) q) q) 0=
    t*lr*wedge r p*wedge q r := by
  rw [planar_volume_jet]; simp only [wedge,pscale]; grind only

theorem angular_flex_jet (p q r : K×K) (h : K) : vol p q r 0 0 h=h*wedge p q := by
  rw [planar_volume_jet]; grind only
#print axioms squared_complex_volume
#print axioms boost_redraw_jet
end LQG.SpinFoam.FlatComplexVolume
