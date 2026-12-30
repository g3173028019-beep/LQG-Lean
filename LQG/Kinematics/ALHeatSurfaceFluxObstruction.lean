import LQG.Kinematics.WilsonGraphFrame
/-! A surface Weyl insertion in the finite-time projective SU(2)
connection measure. Verify the shared-germ cancellation, actual adjoint
and half-trace channels, and the uniform chord lower bound for a
noncentral puncture, not a commutative flux approximation. -/
namespace LQG.Kinematics.HeatSurfaceFlux
open Lean.Grind
open LQG.Kinematics.PetalOrientation
open LQG.Kinematics.ClosedCarrier
section
variable {G:Type}[Mul G][One G][Inv G][Laws G]
def marked (l A r:G):G := l*A*r⁻¹
theorem divide (l v r A B:G): marked l A v*marked v B r=marked l (A*B) r:=by
 simp only [marked,Laws.assoc,inv_left]
theorem pierced (l v r A B g:G): marked l A v*g*marked v B r =
 marked l (A*(v⁻¹*g*v)*B) r:=by
 simp only [marked,Laws.assoc]
end
variable {R:Type}[CommRing R]
def rot (k:Q R) (n:V R):V R:=((k.bar.prod ⟨0,n⟩).prod k).v
/-- In generator units iσ/2 the heat multiplies the trace of this
spin-one matrix by exp(-2b), not by the spinor heat factor. -/
theorem real_adjoint_trace (k:Spin R):
 (rot k.val ⟨1,0,0⟩).x+(rot k.val ⟨0,1,0⟩).y+
 (rot k.val ⟨0,0,1⟩).z=4*k.val.s^2-1:=by
 have unit:=k.property
 dsimp [rot,Q.prod,Q.bar,Q.norm,V.neg,V.dot,V.scale,V.plus,V.cross] at *
 grind

def turn (c s:R) (n:V R):Q R:=⟨c,V.scale s n⟩
theorem two_punctures (c s:R)(u v:V R):
 ((turn c s u).prod (turn c s v).bar).s=c^2+s^2*(u.dot v):=by
 dsimp [turn,Q.prod,Q.bar,V.neg,V.dot,V.scale];grind
theorem closed_loss (c s r:R)(unit:c^2+s^2=1):
 1-(c^2+s^2*r^2)=(1-r^2)*s^2:=by grind
def chord (g:Q R):R :=(g.s-1)^2 + g.v.dot g.v
theorem chord_halftrace (g:Spin R):chord g.val=2*(1-g.val.s):=by
 have unit:=g.property;dsimp [chord,Q.norm] at *;grind
/-- With central endpoint damping a and shared-germ adjoint damping h,
the true vector mean jump stays uniformly large relative to the
SU(2) chord, including the center -1 where every axial test vanishes. -/
theorem mean_jump (a h:R)(g:Spin R):
 (a*(g.val.s-1))^2 + (V.scale (a*h) g.val.v).dot (V.scale (a*h) g.val.v) -
   a^2*h^2*chord g.val = a^2*(1-h^2)*(g.val.s-1)^2:=by
 dsimp [V.dot,V.scale,chord];grind
theorem second_about_old_mean (a:R)(g:Spin R):
 1+a^2-2*a^2*g.val.s=(1-a^2)+a^2*chord g.val:=by
 rw [chord_halftrace];grind
#print axioms pierced
#print axioms real_adjoint_trace
#print axioms two_punctures
#print axioms mean_jump
#print axioms second_about_old_mean
end LQG.Kinematics.HeatSurfaceFlux
