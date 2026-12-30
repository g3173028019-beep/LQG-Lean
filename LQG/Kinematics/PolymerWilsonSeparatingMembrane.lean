import LQG.Kinematics.PolymerWilsonSliceSpectrum
/-! For arbitrary smooth/analytic separating membranes, not only
coordinate planes: every interior reference arc ending at an isolated
apex crosses the membrane. We prove the sign change on a real interval
from the least-upper-bound property and openness of each side; no
crossing is built into the neighborhood condition. -/
namespace LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane
open Lean.Grind Tetra
open LQG.Kinematics.PetalOrientation.WilsonReference.Flux (north)
abbrev Tip:=LQG.Kinematics.PetalOrientation.WilsonReference.Flux.Port
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def unit (x:R):Prop:=0≤x ∧ x≤1
def orderComplete (R:Type) [LE R]:Prop:=
 ∀P:R→Prop,(∃x,P x)→(∃y,∀x,P x→x≤y)→∃c,(∀x,P x→x≤c) ∧ ∀y,(∀x,P x→x≤y)→c≤y
def openSides (f:R→R):Prop:=∀x,unit x→∃d:R,0<d ∧
 ∀y,unit y→x-d<y→y<x+d→(f x<0→f y<0) ∧ (0<f x→0<f y)
theorem smaller (a b:R)(ap:0<a)(bp:0<b):∃t:R,0<t ∧ t<a ∧ t<b:=by
 classical
 let k:=if a≤b then a else b
 have hk:0<k ∧ k≤a ∧ k≤b:=by dsimp [k];split <;> grind
 have h:2*(2:R)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have p:=OrderedRing.mul_pos hk.1 (Field.IsOrdered.inv_pos_iff.mpr (show (0:R)<2 by grind))
 exact ⟨k*(2:R)⁻¹,p,by grind,by grind⟩
theorem crosses (complete:orderComplete R)(f:R→R)(o:openSides f)(lo:f 0<0)(hi:0<f 1):
 ∃c:R,0<c ∧ c<1 ∧ f c=0:=by
 let P:=fun x:R=>unit x ∧ f x≤0
 have p0:P 0:=⟨⟨by grind,by grind⟩,by grind⟩
 obtain ⟨c,upper,minimal⟩:=complete P ⟨0,p0⟩ ⟨1,fun _ h=>h.1.2⟩
 have inC:unit c:=⟨upper 0 p0,minimal 1 (fun _ h=>h.1.2)⟩
 obtain ⟨d,dp,close⟩:=o c inC
 have notneg:¬f c<0:=by
  intro neg;have room:0<1-c:=by obtain ⟨_,cu⟩:=inC;by_cases e:c=1 <;> grind
  obtain ⟨t,tp,td,tr⟩:=smaller d (1-c) dp room
  have inside:unit (c+t):=by obtain ⟨cl,cu⟩:=inC;constructor <;> grind
  have sign:=(close (c+t) inside (by grind) (by grind)).1 neg
  have contra:=upper (c+t) ⟨inside,by grind⟩;grind
 have notpos:¬0<f c:=by
  intro plus;have cp:0<c:=by obtain ⟨cl,_⟩:=inC;by_cases e:c=0 <;> grind
  obtain ⟨t,tp,td,tc⟩:=smaller d c dp cp
  have bd:∀x,P x→x≤c-t:=by
   intro x hx;by_cases already:x≤c-t
   · exact already
   · have u:=upper x hx
     have h:=(close x hx.1 (by grind) (by grind)).2 plus;have n:=hx.2;grind
  have m:=minimal (c-t) bd;grind
 have z:f c=0:=by grind
 obtain ⟨cl,cu⟩:=inC;exact ⟨c,by by_cases e:c=0 <;> grind,by by_cases e:c=1 <;> grind,z⟩
def path (p:Tip)(t:R):V R:=arc (north p) 1 t
def foot:Tip→Site | .a=>.a | .b=>.b | .c=>.c
theorem ends (p:Tip):path p (0:R)=vertex (foot p) ∧ path p (1:R)=vertex .north:=by
 have z:=endpoints (north p) (1:R)
 cases p <;> exact z
theorem three (complete:orderComplete R)(height:V R→R)
 (cont:∀p,openSides (fun t=>height (path p t)))
 (bottom:∀p,height (vertex (foot p))<0)(top:0<height (vertex .north)):
 ∀p,∃t:R,0<t ∧ t<1 ∧ height (path p t)=0:=by
 intro p;apply crosses complete _ (cont p)
 · rw [(ends p).1];exact bottom p
 · rw [(ends p).2];exact top
theorem independent (p q:Tip)(s t:R)(s0:0<s)(s1:s<1)(t0:0<t)(t1:t<1)
 (eq:path p s=path q t):p=q:=by
 obtain ⟨a,b,_⟩:=positive 1 s (by grind) (by grind) s0 s1
 obtain ⟨c,d,_⟩:=positive 1 t (by grind) (by grind) t0 t1
 have e:=distinct_cones (north p) (north q) _ _ _ _ a b c d eq
 cases p <;> cases q <;> first | rfl | contradiction
#print axioms crosses
#print axioms three
#print axioms independent
end LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane
