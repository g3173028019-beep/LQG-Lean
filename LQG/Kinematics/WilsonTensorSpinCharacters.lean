import LQG.Kinematics.WilsonFrameAlignment
/-! The spin-one and spin-two traces are obtained by tracing actual tensor
actions, not by assuming the desired low-spin character polynomials.
Represent a traceless symmetric covariant tensor in three dimensions by
its xx, yy, xy, xz, yz entries and pull it back by quaternion conjugation. -/
namespace LQG.Kinematics.PetalOrientation.TensorSpin
universe u
variable {R:Type u} [Lean.Grind.CommRing R]
structure S2 (R:Type u) where
  xx:R
  yy:R
  xy:R
  xz:R
  yz:R
def form (T:S2 R) (v w:V R):R:=
  T.xx*v.x*w.x+T.yy*v.y*w.y-(T.xx+T.yy)*v.z*w.z+
  T.xy*(v.x*w.y+v.y*w.x)+T.xz*(v.x*w.z+v.z*w.x)+T.yz*(v.y*w.z+v.z*w.y)
def rotated (q:Q R) (T:S2 R):S2 R:=
  let X:=q.act V.ex;let Y:=q.act V.ey;let Z:=q.act V.ez
  ⟨form T X X,form T Y Y,form T X Y,form T X Z,form T Y Z⟩
theorem tracefree (q:Q R) (T:S2 R):
    form T (q.act V.ez) (q.act V.ez)= -((rotated q T).xx+(rotated q T).yy):=by
  dsimp [rotated,form,Q.act,Q.prod,Q.bar,V.ex,V.ey,V.ez,V.dot,V.cross,V.plus,V.scale,V.neg];grind
theorem transformed (q:Q R) (T:S2 R) (v w:V R):
    form (rotated q T) v w=form T (q.act v) (q.act w):=by
  dsimp [rotated,form,Q.act,Q.prod,Q.bar,V.ex,V.ey,V.ez,V.dot,V.cross,V.plus,V.scale,V.neg];grind
def trace1 (q:Q R):R:=(q.act V.ex).x+(q.act V.ey).y+(q.act V.ez).z
def trace2 (q:Q R):R:=
  (rotated q ⟨1,0,0,0,0⟩).xx+(rotated q ⟨0,1,0,0,0⟩).yy+
  (rotated q ⟨0,0,1,0,0⟩).xy+(rotated q ⟨0,0,0,1,0⟩).xz+(rotated q ⟨0,0,0,0,1⟩).yz
theorem spin_one (q:Q R) (h:q.norm=1):trace1 q=q.tr*q.tr-1:=by
  dsimp [Q.norm,V.dot] at h
  dsimp [trace1,Q.tr,Q.act,Q.prod,Q.bar,V.ex,V.ey,V.ez,V.dot,V.cross,V.plus,V.scale,V.neg];grind
theorem spin_two (q:Q R) (h:q.norm=1):
    trace2 q=(q.tr*q.tr)*(q.tr*q.tr)-3*(q.tr*q.tr)+1:=by
  have hs:q.norm*q.norm=1:=by rw [h];grind
  dsimp [Q.norm,V.dot] at h hs
  dsimp [trace2,rotated,form,Q.tr,Q.act,Q.prod,Q.bar,V.ex,V.ey,V.ez,V.dot,V.cross,V.plus,V.scale,V.neg];grind
#print axioms tracefree
#print axioms transformed
#print axioms spin_one
#print axioms spin_two
end LQG.Kinematics.PetalOrientation.TensorSpin
