import LQG.Kinematics.WilsonTwoPetalMatrix
/-! A real 2x2 unipotent and its Hermitian transpose on two actual
independent SU(2)-complexified petals. The pair has a closed real
Gauss polar representative although either single complex character
is vacuum. Everything here uses the true matrices. -/
namespace LQG.Kinematics.PolarRefinementWitness
open Lean.Grind
open LQG.Kinematics.TwoPetal
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def upper (u:R):M R:=⟨1,u,0,1⟩
def lower (u:R):M R:=⟨1,0,u,1⟩
def boost (u r:R):M R:=⟨(2+u^2)/r,u/r,u/r,2/r⟩
def rotate (u r:R):M R:=⟨2/r,u/r,-u/r,2/r⟩
def trans (m:M R):M R:=⟨m.a,m.c,m.b,m.d⟩
def transport (u l:M R):M R:=(u.adj.prod l).prod u
def gauss (u l:M R):M R:=l.sub (transport u l)
theorem polar (u r:R)(root:r^2=4+u^2)(n:r≠0):
 (boost u r).prod (rotate u r)=upper u ∧
 (rotate u r).det=1 ∧ (boost u r).det=1 ∧
 (rotate u r).adj=trans (rotate u r):=by
 constructor
 · apply M.ext <;> dsimp [boost,rotate,upper,M.prod] <;>grind
 constructor
 · dsimp [rotate,M.det];grind
 constructor
 · dsimp [boost,M.det];grind
 · apply M.ext <;> dsimp [rotate,M.adj,trans] <;>grind
theorem readout (u r:R)(root:r^2=4+u^2)(n:r≠0):
 (upper u).tr=2 ∧ (lower u).tr=2 ∧ ((upper u).prod (lower u)).tr=2+u^2 ∧
 (rotate u r).tr=4/r ∧ (boost u r).tr=r:=by
 dsimp [upper,lower,rotate,boost,M.prod,M.tr];grind
theorem inverse_adj (u:M R):u.adj.adj=u:=by apply M.ext <;>dsimp [M.adj]<;>grind
/-- When the second loop has real holonomy U^-1 and carries the
transported same electric color, the true vertex Gauss sum vanishes,
not just its center parity or a trace. -/
theorem pair_closed (u l:M R)(h:u.det=1):
 (gauss u l).add (gauss u.adj (transport u l))=⟨0,0,0,0⟩:=by
 have restore:transport u.adj (transport u l)=l:=by
   unfold transport;rw [inverse_adj]
   change (u.prod ((u.adj.prod l).prod u)).prod u.adj=l
   rw [←M.assoc,←M.assoc,M.adj_right u h,M.eyeL,M.assoc,M.adj_right u h,M.eyeR]
 unfold gauss;rw [restore]
 apply M.ext <;> dsimp [M.add,M.sub] <;>grind
theorem nonvacuum (u r:R)(u0:u≠0)(root:r^2=4+u^2)(r0:0<r):
 (rotate u r).tr≠2:=by
 intro h;dsimp [rotate,M.tr] at h;grind
#print axioms polar
#print axioms readout
#print axioms pair_closed
#print axioms nonvacuum
end LQG.Kinematics.PolarRefinementWitness
