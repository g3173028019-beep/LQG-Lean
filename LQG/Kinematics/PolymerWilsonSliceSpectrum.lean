import LQG.Kinematics.PolymerWilsonPunctureCasimir
import LQG.Kinematics.PolymerBipyramidInteriorAreaCut
/-! Actual occupied cylinder amplitude on the spatial slice. At every
one of its punctures and for arbitrary spectator coefficient, measure
the sum of six genuine finite flux insertions. The t→0 Casimir follows
from a uniform bound; no angular momentum label is used as input. -/
namespace LQG.Kinematics.PetalOrientation.WilsonReference.Flux
open Lean.Grind MixedOrbit
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor
open LQG.Kinematics.ClosedCarrier
universe u
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def groupPart (h:Links R)(e:Bond5):Spin R:=(h e).2⁻¹*(h e).1
def omitCap (h:Links R):R:=
 (faceChar (h .ab).1 (h .ab).2)*(faceChar (h .ac).1 (h .ac).2)*(faceChar (h .bc).1 (h .bc).2)*
 (faceChar (h .as_).1 (h .as_).2)*(faceChar (h .bs).1 (h .bs).2)*(faceChar (h .cs).1 (h .cs).2)
inductive Port | a | b | c deriving DecidableEq
def north:Port→Bond5 | .a=>.an | .b=>.bn | .c=>.cn
theorem actual_bonds (e:Bond5): e∈Spatial.Cage.northBonds ↔ ∃p:Port,e=north p:=by
 constructor
 · intro h
   have all:e=.an ∨ e=.bn ∨ e=.cn:=by simpa [Spatial.Cage.northBonds] using h
   rcases all with a|a|a
   · exact ⟨.a,a⟩
   · exact ⟨.b,a⟩
   · exact ⟨.c,a⟩
 · rintro ⟨p,rfl⟩;cases p <;> decide
def amp (c:R)(a b d:Spin R):R:=c*vectorChar a*vectorChar b*vectorChar d
theorem assembled (h:Links R):witness h=amp (omitCap h) (groupPart h .an) (groupPart h .bn) (groupPart h .cn):=by
 dsimp [witness,product,omitCap,amp,faceChar,groupPart];grind
def onOne (p:Port)(k:Spin R)(c:R)(a b d:Spin R):R:=match p with
 | .a=>amp c (k*a) b d | .b=>amp c a (k*b) d | .c=>amp c a b (k*d)
def shift (p:Port)(i:Axis)(t c:R)(a b d:Spin R):R:=
 onOne p (spike i t) c a b d+onOne p (spike i (-t)) c a b d-2*amp c a b d
theorem measured (p:Port)(t c:R)(a b d:Spin R):
 shift p .x t c a b d+shift p .y t c a b d+shift p .z t c a b d=
 -t*t*rate t*amp c a b d:=by
 have q (g):=full_difference t g
 cases p <;> first |
  (have x:=q a;dsimp only [shift,onOne,amp,delta] at x ⊢;grind) |
  (have x:=q b;dsimp only [shift,onOne,amp,delta] at x ⊢;grind) |
  (have x:=q d;dsimp only [shift,onOne,amp,delta] at x ⊢;grind)
theorem bounded_character (g:Spin R): -1≤vectorChar g ∧ vectorChar g≤3:=by
 have n:=g.property;dsimp [Q.norm,V.dot] at n
 have a:=sq g.val.s;have b:=sq g.val.v.x;have c:=sq g.val.v.y;have d:=sq g.val.v.z;rw [trace_char];grind
/-- The stereographic curve is normalized at the identity to the
generator iσ/2 (up to the harmless global axis orientation):
tangent component divided by t = 8/(16+t²) = 1/2+O(t²). -/
theorem angular_units (t:R):
 0≤1-16*(den t)⁻¹ ∧ 16*(1-16*(den t)⁻¹)≤t*t ∧
 (1-(16-t*t)*(den t)⁻¹)*den t=2*t*t:=by
 have n:=sq t;have d:=den_pos t;have i:=den_inv t
 have prod:den t*(1-16*(den t)⁻¹)=t*t:=by unfold den at i ⊢;grind
 have b:0≤1-16*(den t)⁻¹:=by
   by_cases h:0≤1-16*(den t)⁻¹
   · exact h
   · have m:=OrderedRing.mul_pos d (show 0<16*(den t)⁻¹-1 by grind);grind
 have non:=OrderedRing.mul_nonneg n b
 refine ⟨b,?_,?_⟩
 · unfold den at i prod non ⊢;grind
 · unfold den at i ⊢;grind
/-- Positive root of explicitly measured mode amplitudes converges
to √2 without assuming a full spectrum/functional calculus. -/
theorem positive_root_error (t r z:R)(rp:0≤r)(rr:r*r=2)(zp:0≤z)(zz:z*z=rate t):
 0≤r-z ∧ r-z≤t*t:=by
 have err:=rate_error t
 have one:1≤r:=by
   by_cases h:1≤r
   · exact h
   · have p:=OrderedRing.mul_pos (show 0<1-r by grind) (show 0<1+r by grind);grind
 have up:z≤r:=by
   by_cases h:z≤r
   · exact h
   · have p:=OrderedRing.mul_pos (show 0<z-r by grind) (show 0<r+z by grind);grind
 have p:=OrderedRing.mul_nonneg (show 0≤r-z by grind) (show 0≤r+z-1 by grind)
 grind
#print axioms assembled
#print axioms measured
#print axioms angular_units
#print axioms positive_root_error
end LQG.Kinematics.PetalOrientation.WilsonReference.Flux
