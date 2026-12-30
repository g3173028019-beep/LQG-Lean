import LQG.Kinematics.KSAreaCrossingWilson
/-! A genuinely embedded piecewise analytic closed loop with both
ends of the two half-links at the same two physical vertices. Near the
active puncture they are the positive/negative halves of one regular
analytic polynomial, not artificial independent signed labels. -/
namespace LQG.Kinematics.KS.AreaCross.Shape
open Lean.Grind
open LQG.Kinematics.PetalOrientation (V)
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def curve (t:R):V R:=⟨t*t,0,t*(1-t*t)⟩
def upper (t:R):V R:=curve t
def lower (t:R):V R:=curve (-t)
def origin:V R:=⟨0,0,0⟩
def far:V R:=⟨1,0,0⟩
def disk (v:V R):Prop:=v.z=0 ∧ 4*(v.x*v.x+v.y*v.y)<1
theorem endpoints:upper (0:R)=origin ∧ lower (0:R)=origin ∧ upper (1:R)=far ∧ lower (1:R)=far ∧
 disk (origin:V R) ∧ ¬disk (far:V R):=by
 refine ⟨?_,?_,?_,?_,?_,?_⟩
 all_goals first | (apply V.ext <;> dsimp [upper,lower,origin,far,curve] <;> grind) | (dsimp [disk,origin,far];grind)
theorem sides {t:R}(p:0<t)(q:t<1):0<(upper t).z ∧ (lower t).z<0:=by
 have m:=OrderedRing.mul_pos (show 0<1-t by grind) (show 0<1+t by grind)
 have rest:0<1-t*t:=by grind
 have m':=OrderedRing.mul_pos p rest;dsimp [upper,lower,curve];grind
theorem embedding (s t:R)(inside:0≤s)(inside':0≤t)(eq:(upper s).x=(upper t).x):s=t:=by
 dsimp [upper,curve] at eq
 by_cases a:s<t
 · have m:=OrderedRing.mul_pos (show 0<t-s by grind) (show 0<t+s by grind);grind
 by_cases b:t<s
 · have m:=OrderedRing.mul_pos (show 0<s-t by grind) (show 0<t+s by grind);grind
 grind
theorem distinct_interior {s t:R}(s0:0<s)(s1:s<1)(t0:0<t)(t1:t<1):upper s≠lower t:=by
 intro eq;have u:=(sides s0 s1).1;have v:=(sides t0 t1).2;rw [eq] at u;grind
/-- The cubic is regular even at its turning points: its derivative
(2t,0,1−3t²) cannot vanish. At the puncture the z speed is +1. -/
theorem no_both_zero (t:R):¬(2*t=0 ∧ 1-3*(t*t)=0):=by
 rintro ⟨p,q⟩
 have tt:t=0:=by grind
 rw [tt] at q
 grind
theorem divided (t s:R):
 (curve (t+s)).x-(curve t).x=s*(2*t+s) ∧
 (curve (t+s)).z-(curve t).z=s*(1-3*t*t-3*t*s-s*s):=by dsimp [curve];constructor <;> grind
#print axioms endpoints
#print axioms distinct_interior
#print axioms no_both_zero
end LQG.Kinematics.KS.AreaCross.Shape
