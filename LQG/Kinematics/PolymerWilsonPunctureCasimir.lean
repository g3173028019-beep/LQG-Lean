import LQG.Kinematics.PolymerBoundaryWilsonCovariance
/-! Direct flux Casimir of a single physical interior Wilson puncture.
Use an honest one-parameter rational curve in SU(2) with infinitesimal
generator iσ/2, not an asserted j(j+1) table. A normalized central
finite difference is exact at every nonzero step and converges
quadratically to the Laplacian eigenvalue −2. -/
namespace LQG.Kinematics.PetalOrientation.WilsonReference.Flux
open Lean.Grind MixedOrbit
open LQG.Kinematics.ClosedCarrier
universe u
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
inductive Axis | x | y | z deriving DecidableEq
def coordinate (i:Axis)(v:V R):R:=match i with | .x=>v.x | .y=>v.y | .z=>v.z
def along (i:Axis)(u:R):V R:=match i with | .x=>⟨u,0,0⟩ | .y=>⟨0,u,0⟩ | .z=>⟨0,0,u⟩
def den (t:R):R:=16+t*t
theorem sq (a:R):0≤a*a:=by
 by_cases h:0≤a
 · exact OrderedRing.mul_nonneg h h
 · have n:0≤ -a:=by grind
   have p:=OrderedRing.mul_nonneg n n;grind
theorem den_pos (t:R):0<den t:=by
 have h:=sq t;unfold den;grind
theorem den_inv (t:R):den t*(den t)⁻¹=1:=Field.mul_inv_cancel (by have h:=den_pos t;grind)
def spike (i:Axis)(t:R):Spin R:=
 let iv:=(den t)⁻¹
 ⟨⟨(16-t*t)*iv,along i (8*t*iv)⟩,by
  have p:=den_inv t
  have pp:den t*den t*iv*iv=1:=by dsimp [iv];grind
  have ar:(16-t*t)*(16-t*t)*(iv*iv)+(8*t*iv)*(8*t*iv)=den t*den t*iv*iv:=by unfold den;grind
  cases i <;> dsimp [Q.norm,V.dot,along] <;> grind⟩
theorem numerator (i:Axis)(t:R)(g:Spin R):
 den t*(spike i t*g).val.s=(16-t*t)*g.val.s-8*t*coordinate i g.val.v:=by
 have iv:=den_inv t
 have e:(spike i t*g).val.s=((16-t*t)*g.val.s-8*t*coordinate i g.val.v)*(den t)⁻¹:=by
   change (16-t*t)*(den t)⁻¹*g.val.s - (along i (8*t*(den t)⁻¹)).dot g.val.v=_
   cases i <;> dsimp [V.dot,coordinate,along] <;> grind
 rw [e];grind
theorem trace_char (g:Spin R):vectorChar g=4*g.val.s*g.val.s-1:=by
 rw [is_triplet];dsimp [tr2,Q.tr];grind
def delta (i:Axis)(t:R)(g:Spin R):R:=
 vectorChar (spike i t*g)+vectorChar (spike i (-t)*g)-2*vectorChar g
theorem chord (i:Axis)(t:R)(g:Spin R):
 den t*den t*delta i t g=512*t*t*(coordinate i g.val.v*coordinate i g.val.v-g.val.s*g.val.s):=by
 have p:=numerator i t g;have m:=numerator i (-t) g
 have even:den (-t)=den t:=by unfold den;grind
 rw [even] at m
 have p2:(den t*(spike i t*g).val.s)*(den t*(spike i t*g).val.s)=
  ((16-t*t)*g.val.s-8*t*coordinate i g.val.v)*((16-t*t)*g.val.s-8*t*coordinate i g.val.v):=by rw [p]
 have m2:(den t*(spike i (-t)*g).val.s)*(den t*(spike i (-t)*g).val.s)=
  ((16-(-t)*(-t))*g.val.s-8*(-t)*coordinate i g.val.v)*((16-(-t)*(-t))*g.val.s-8*(-t)*coordinate i g.val.v):=by rw [m]
 dsimp only [delta];rw [trace_char,trace_char,trace_char]
 unfold den at p2 m2 ⊢;grind
theorem angular (t:R)(g:Spin R):den t*den t*(delta .x t g+delta .y t g+delta .z t g)=
 -512*t*t*vectorChar g:=by
 have x:=chord .x t g;have y:=chord .y t g;have z:=chord .z t g
 have n:=g.property
 dsimp [Q.norm,V.dot] at n;dsimp [coordinate] at x y z;rw [trace_char]
 grind
def rate (t:R):R:=512*(den t)⁻¹*(den t)⁻¹
theorem rate_exact (t:R):den t*den t*rate t=512:=by
 have p:=den_inv t;dsimp [rate];grind
theorem rate_error (t:R):0≤2-rate t ∧ 2-rate t≤t*t:=by
 have p:=rate_exact t;have n:=sq t
 have d:=OrderedRing.mul_pos (den_pos t) (den_pos t)
 have pos:0≤(64+2*t*t)*(t*t):=OrderedRing.mul_nonneg (by grind) n
 have higher:=sq (t*t)
 have big:0≤(192+30*t*t+t*t*(t*t))*(t*t):=OrderedRing.mul_nonneg (by grind) n
 constructor
 · by_cases h:0≤2-rate t
   · exact h
   · have c:=OrderedRing.mul_pos d (show 0<rate t-2 by grind);unfold den at c p;grind
 · by_cases h:2-rate t≤t*t
   · exact h
   · have c:=OrderedRing.mul_pos d (show 0<2-rate t-t*t by grind);unfold den at c p;grind
theorem full_difference (t:R)(g:Spin R):
 delta .x t g+delta .y t g+delta .z t g= -t*t*rate t*vectorChar g:=by
 have h:=angular t g;have r:=rate_exact t
 have n:=den_pos t
 have e:den t*den t*((delta .x t g+delta .y t g+delta .z t g)+t*t*rate t*vectorChar g)=0:=by grind
 have i:=den_inv t;grind
/-- Any two outside transports from subdividing the punctured limb
can be different and need not commute. The same raw response follows. -/
theorem inserted (l r:Spin R)(i:Axis)(t:R):
 vectorChar (l*spike i t*r)+vectorChar (l*spike i (-t)*r)-2*vectorChar (l*r)=delta i t (r*l):=by
 unfold delta
 rw [Laws.assoc,Laws.assoc,cyclic l _,cyclic l _,cyclic l _,Laws.assoc,Laws.assoc]
#print axioms chord
#print axioms rate_error
#print axioms full_difference
#print axioms inserted
end LQG.Kinematics.PetalOrientation.WilsonReference.Flux
