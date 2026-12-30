import LQG.Kinematics.KSRankOnePhysicalWinding
/-! Real pullback of the SU(2) volume form along the full
circle-valued rank-one stabilizer g=cos φ+n sin φ. The oscillating
colour n changes the degree of the genuine SU(2) gauge, although
it drops out of the electric KS phase. -/
namespace LQG.Kinematics.KS.OneRank.Winding
open Lean.Grind
open LQG.Kinematics.PetalOrientation (Q V)
variable {R:Type}[CommRing R]
def four (a b c d:Q R):R:=a.s*V.vol b.v c.v d.v-b.s*V.vol a.v c.v d.v+
 c.s*V.vol a.v b.v d.v-d.s*V.vol a.v b.v c.v
def velocity (n dn:V R)(c s h:R):Q R:=gradQ n dn s (-s*h) (c*h)
theorem tangent_det (n u v w:V R)(nn:n.dot n=1)
 (p:n.dot u=0)(q:n.dot v=0)(r:n.dot w=0):V.vol u v w=0:=by
 have h:(n.dot n)*V.vol u v w=(n.dot u)*V.vol n v w+
  (n.dot v)*V.vol u n w+(n.dot w)*V.vol u v n:=by
  dsimp [V.vol,V.dot,V.cross];grind
 rw [nn,p,q,r] at h;grind
theorem raw_volume (n u v w:V R)(c s i j k:R):
 four (expQ n c s) (velocity n u c s i) (velocity n v c s j) (velocity n w c s k)=
 c*s*s*s*V.vol u v w+(c*c+s*s)*s*s*
  (i*V.vol n v w-j*V.vol n u w+k*V.vol n u v):=by
 dsimp [four,velocity,expQ,gradQ,V.vol,V.dot,V.cross,V.scale,V.plus];grind
theorem actual_volume (n u v w:V R)(nn:n.dot n=1)(nu:n.dot u=0)(nv:n.dot v=0)(nw:n.dot w=0)
 (c s i j k:R)(cs:c*c+s*s=1):
 four (expQ n c s) (velocity n u c s i) (velocity n v c s j) (velocity n w c s k)=
 s*s*(i*V.vol n v w-j*V.vol n u w+k*V.vol n u v):=by
 rw [raw_volume,tangent_det n u v w nn nu nv nw,cs];grind
#print axioms actual_volume
end LQG.Kinematics.KS.OneRank.Winding
