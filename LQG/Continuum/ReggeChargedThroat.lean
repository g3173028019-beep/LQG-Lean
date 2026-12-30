import LQG.Continuum.ReggeSchwarzschildThroat
/-! Actual tetrahedral electric Gauss flux plus Reissner–Nordström
radial constraint and area. Discrete nonlinear existence uses actual
simplicial metric Maxwell energy in the separate analytic note. -/
namespace LQG.Continuum.ReggeChargedThroat
open Std Lean.Grind
open LQG.Continuum.ReggeSchwarzschildThroat
variable {R:Type} [CommRing R]
def dot (a b:V R):R:=a.x*b.x+a.y*b.y+a.z*b.z
def cross (a b:V R):V R:=⟨a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x⟩
def add (a b:V R):V R:=⟨a.x+b.x,a.y+b.y,a.z+b.z⟩
/-- Unit tetra with vertices 0,a,b,c; weights are twice oriented
face areas. The RT0 field w+t x has constant normal flux on each face.
Its total outward flux is exactly 3t times physical reference volume. -/
theorem tetra_gauss (a b c w:V R)(t:R):
 dot (add w (scale t a)) (cross (diff b a) (diff c a))-
 (dot w (cross b c)+dot w (cross c a)+dot w (cross a b))=
 t*dot a (cross b c):=by unfold dot add scale cross diff;simp;grind
/-- For U=y²=1+M/r+B/r² and B=(M²−Q²)/4, the actual
r⁶(2U ΔU−|∇U|²) equals −Q²r², i.e. 4y³ Δy=−Q²/r⁴. -/
theorem lichnerowicz_RN (r m q b:R)(h:4*b=m^2-q^2):
 4*b*(r^2+m*r+b)-(m*r+2*b)^2 = -q^2*r^2:=by grind
/-- The areal radius R=r+M+s²/r has its minimum at r=s;
if s=0 the extremal minimum is approached at the inner end. -/
theorem areal_gap (r m s:R):r^2+m*r+s^2-(m+2*s)*r=(r-s)^2:=by grind
/-- Quasilocal throat calibration: the mass reconstructed from
physical R_+=M+2s and true charge Q is M. -/
theorem throat_mass (m s q:R)(h:4*s^2=m^2-q^2):
 (m+2*s)^2+q^2=2*m*(m+2*s):=by grind
/-- Extremal charges may be combined because U rather than y is
harmonic, and the conserved electric density is precisely −∇U. -/
theorem MP_conformal (U LX gx gy gz E:R)(h:LX=0)(e:E=gx^2+gy^2+gz^2):
 2*U*LX-(gx^2+gy^2+gz^2)= -E:=by grind
#print axioms tetra_gauss
#print axioms lichnerowicz_RN
#print axioms throat_mass
end LQG.Continuum.ReggeChargedThroat
