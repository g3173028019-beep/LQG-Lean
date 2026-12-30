import LQG.Continuum.ReggeFiniteGridFocus
import Init.Data.Rat.Lemmas
/-! Actual rational lattice offsets, including off-crease initial
rays. At congruent pitch 1/(2m) the readout matches the ideal map.
At incommensurate pitch 2/5 the same three probes produce a verifiably
different quadratic, demonstrating why the finite aperture cannot in
general be replaced by a continuum Jacobi field before refinement. -/
namespace LQG.Continuum.NullBeamRat
open Std Lean.Grind NullWaveTrain NullBeam
def bins (m:Nat):Rat:=2*((m:Int):Rat)
def mesh (m:Nat)(h u x:Rat):Rat:=u+h*((((bins m)*(x-u)).floor:Int):Rat)
theorem true_cell (m:Nat)(h u:Rat)(hp:0≤h)(unit:h*bins m=1):
 Covers h (mesh m h u):=by
 intro x
 let z:=bins m*(x-u)
 have lo:=Rat.floor_le z
 have hi:=Rat.lt_floor_add_one z
 rw [Rat.intCast_add] at hi
 have a:=OrderedRing.mul_le_mul_of_nonneg_left lo hp
 have b:=OrderedRing.mul_le_mul_of_nonneg_left (show z≤(z.floor:Rat)+(1:Int) by grind) hp
 unfold mesh;change 0≤x-(u+h*(z.floor:Rat)) ∧ x-(u+h*(z.floor:Rat))≤h
 have zz:h*z=x-u:=by unfold z;grind
 grind
theorem true_half_period (m:Nat)(h u:Rat)(unit:h*bins m=1):Shift (mesh m h u) (1/2):=by
 intro x
 have move:bins m*(x+1/2-u)=bins m*(x-u)+((m:Int):Rat):=by unfold bins;grind
 unfold mesh;rw [move,Rat.floor_add_intCast,Rat.intCast_add]
 unfold bins at unit;grind
/-- No assumed shift-selector here: this is the implemented exact
floor mesh with independently chosen origins on the two waves. -/
theorem resolved_floor_beam (m:Nat)(h u v H:Rat)(unit:h*bins m=1):
 16*gridArea (1/2) (1/2) h (1/2) H (mesh m h u) (mesh m h v)=13-(8*H+1)^2:=
 focus_square (by decide +kernel) (true_half_period m h u unit) (true_half_period m h v unit)
def translated (h u x:Rat):Rat:=u+h*(((x-u)/h).floor:Rat)
private def p:Rat:=2/5
private def f:=translated p (1/10)
private def g:=translated p (-1/14)
private def shot (x y:Rat):Ray Rat:=post (1/2) (1/2) p (1/2) f g x y
/-- These are actual separated rays after both plane crossings.
The reference has a nonzero kick, and was not left at its original
position in computing the observed area. -/
theorem nonaligned_readings:
 ((shot 0 0).p.x,(shot 0 0).p.y,(shot 0 0).v.x,(shot 0 0).v.y)=
   (-1/20,1/20,3/10,-3/70) ∧
 ((shot 1 0).p.x,(shot 1 0).p.y,(shot 1 0).v.x,(shot 1 0).v.y)=
   (31/20,1/20,3/2,221/70) ∧
 ((shot 0 1).p.x,(shot 0 1).p.y,(shot 0 1).v.x,(shot 0 1).v.y)=
   (-1/20,9/20,11/10,-87/70):=by decide +kernel
theorem nonaligned_screen (H:Rat):
 625*gridArea (1/2) (1/2) p (1/2) H f g=481-(50*H+9)^2:=by
 let X:=relativeRay (shot 1 0) (shot 0 0);let Y:=relativeRay (shot 0 1) (shot 0 0)
 have c:area X.p Y.p=16/25:=by decide +kernel
 have b:area X.v Y.p+area X.p Y.v= -36/25:=by decide +kernel
 have a:area X.v Y.v= -4:=by decide +kernel
 have E:gridArea (1/2) (1/2) p (1/2) H f g=area X.p Y.p+H*(area X.v Y.p+area X.p Y.v)+H^2*area X.v Y.v:=
   measured_polynomial ..
 rw [E,c,b,a];grind
theorem mesh_moves_focus:
 0<gridArea (1/2) (1/2) p (1/2) (1/4) f g ∧
 gridArea (1/2) (1/2) p (1/2) (4/15) f g<0 ∧
 0<beamArea (1/2+1/2:Rat) 2 (1/2) (4/15):=by decide +kernel
#print axioms true_cell
#print axioms resolved_floor_beam
#print axioms nonaligned_screen
#print axioms mesh_moves_focus
end LQG.Continuum.NullBeamRat
