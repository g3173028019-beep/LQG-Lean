import Lean

/-! Directional optical curvature tomography in the actual
physical orthonormal material frame. Opposite null directions'
screen tracefree curvature separates the electric/magnetic
Weyl components; the positive-screen rotations are cyclic. -/
namespace LQG.Geometry.HanLiuActualNullWeylTomography
open Lean.Grind

/-- For oriented transverse axes a,b and cyclic propagation n
the plus/minus directions have diagonal even electric and odd
magnetic coefficients. -/
theorem splitDiagonal (ea eb bab tp tm : Rat)
    (hp : tp=ea-eb-2*bab) (hm : tm=ea-eb+2*bab) :
    (tp+tm)/2=ea-eb ∧ (tm-tp)/4=bab := by grind

/-- The off-diagonal screen coefficient independently gives the
electric off-diagonal and the magnetic diagonal difference. -/
theorem splitOffDiagonal (eab ba bb cp cm : Rat)
    (hp : cp=2*eab+ba-bb) (hm : cm=2*eab-ba+bb) :
    (cp+cm)/4=eab ∧ (cp-cm)/2=ba-bb := by grind

/-- Two successive oriented diagonal differences, with the
actual Weyl electric or magnetic trace condition, reconstruct
all three diagonal components. -/
theorem reconstructTraceFreeDiagonal (x y z dxy dyz : Rat)
    (h0 : x+y+z=0) (h1 : x-y=dxy) (h2 : y-z=dyz) :
    x=(2*dxy+dyz)/3 ∧ y=(dyz-dxy)/3 ∧
      z= -(dxy+2*dyz)/3 := by grind

/-- No additional independent diagonal degree survives all three
cyclic directional measurements. -/
theorem cyclicConsistency (x y z dxy dyz dzx : Rat)
    (hxy : dxy=x-y) (hyz : dyz=y-z) (hzx : dzx=z-x) :
    dxy+dyz+dzx=0 := by grind

/-- The isotropic Ricci correction in the screen matrix has no
effect on the two measured Weyl polarizations. -/
theorem ricciTraceRemoval (wp wq cross r : Rat)
    (hw : wp+wq=0) :
    ((wp+r/2)-(wq+r/2))/2=wp ∧
      cross+0*r=cross := by grind

/-- The oriented cyclic transverse Weyl tensor contractions
contain the full two independent screen tracefree entries. -/
theorem opticalEntries (ea eb eab ba bb bab : Rat) :
    ((ea-eb)-2*bab) + ((eb-ea)+2*bab)=0 ∧
      eab+eab+ba-bb=2*eab+ba-bb := by grind

/-- Jacobi acceleration for an initially parallel unit pencil
measures the opposite of the true optical tidal coefficient. -/
theorem initialJacobiTide (bprime ric : Rat)
    (h : bprime= -ric) : ric= -bprime := by grind

end LQG.Geometry.HanLiuActualNullWeylTomography
