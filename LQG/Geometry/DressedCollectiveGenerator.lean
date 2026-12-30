import LQG.Geometry.DressedFourRayGrasps
/-! A genuine collective generator, not just finite pi rotations with
a new label: its entire Cayley rotation curve on the eight-face block.
Reading the exact first coefficient gives twice the signed pi-rotation
matrix with respect to the Cayley parameter. -/
namespace LQG.Geometry.DressedCollectiveGenerator
open Lean.Grind Std
open LQG.Geometry.SchwingerShapeReduction (Leg)
open LQG.Geometry.CoherentMatchingTensor (Spinor bracket)
open LQG.Geometry.ComplexFrameProjection (Frame det act)
open LQG.Geometry.FourRaySpinorDressing
open LQG.Geometry.DressedFourRayGrasps (Axis idF idunit pauli units)
variable {R:Type} [CommRing R]
def mix (p q:R) (x y:Spinor R):Spinor R:=fun j=>p*x j+q*y j
def put (j:Leg) (x:Base R) (v:Spinor R):Base R:=fun k=>if k=j then v else x k
def localF (j:Leg) (M:Frame R):Leg→Frame R:=fun k=>if k=j then M else idF
def sep (F:Base R→R):Prop:=∀j x p q u v,F (put j x (mix p q u v))=p*F (put j x u)+q*F (put j x v)
theorem seps (p q:R):sep (state p q):=by
 intro j x r s u v;cases j <;> simp [state,U,V,put,mix,bracket] <;> grind
theorem acting_mix (G:Frame R) (p q:R) (u v:Spinor R):
 act G (mix p q u v)=mix p q (act G u) (act G v):=by funext k;cases k <;> simp [act,mix] <;> grind
theorem replace (G:Leg→Frame R) (j:Leg) (z:Base R) (v:Spinor R):
 transform G (put j z v)=put j (transform G z) (act (G j) v):=by
 funext k;by_cases h:k=j <;> simp [transform,put,h]
theorem keep (F:Base R→R) (m:Leg→Frame R) (S:sep F):sep (fun z=>F (transform m z)):=by
 intro j x p q u v;simp only [replace,acting_mix];exact S _ _ _ _ _ _
theorem base_linear (w:Word R) (F:Base R→R) (h:sep F):sep (baseWord w F):=by
 induction w generalizing F with
 | ident=>exact h
 | shift g _=>exact keep F g h
 | lin a b x y ix iy=>intro j z p q u v;simp only [baseWord,ix F h j z p q u v,iy F h j z p q u v];grind
 | comp a b ia ib=>exact ia _ (ib _ h)
theorem select (j:Leg) (G:Frame R) (z:Base R):transform (localF j G) z=put j z (act G (z j)):=by
 funext k a;by_cases h:k=j
 · subst k;simp [transform,localF,put]
 · cases a <;> simp [transform,localF,put,h,idF,act] <;> grind

def linearFrame (a b:R) (P:Frame R):Frame R:=⟨a+b*P.a,b*P.b,b*P.c,a+b*P.d⟩
theorem linAct (a b:R) (P:Frame R) (z:Spinor R):act (linearFrame a b P) z=mix a b z (act P z):=by
 funext k;cases k <;> simp [linearFrame,act,mix] <;> grind
theorem circle (i a b:R) (ii:i*i= -1) (P:Axis):
 det (linearFrame a b (pauli i P))=a^2+b^2:=by cases P <;> simp only [det,linearFrame,pauli] <;> grind
theorem local_unit (j:Leg) (G:Frame R) (ok:det G=1) (k:Leg):det (localF j G k)=1:=by
 unfold localF;split <;> first | exact ok | exact idunit

def orbit (m:Leg→Nat) (j:Leg) (F:Base R→R) (z:Twin R) (G:Frame R):R:=
 lift m F (both (localF j G) z)
theorem arc (i a b:R) (ii:i*i= -1) (norm:a^2+b^2=1) (j:Leg) (P:Axis) (m:Leg→Nat) (F:Base R→R)
 (hh:sep F) (z:Twin R):
 orbit m j F z (linearFrame a b (pauli i P))=a*lift m F z+b*orbit m j F z (pauli i P):=by
 have prop:=circle i a b ii P;rw [norm] at prop
 unfold orbit
 rw [covariant m _ (local_unit j _ prop),covariant m _ (local_unit j _ (units i ii P))]
 simp only [lift,select,linAct]
 rw [hh];have own:put j (light z) (light z j)=light z:=by funext k;by_cases h:k=j <;> simp [put,h]
 rw [own];grind

/-- h=1/(1+t²). This is an equality of the *actual* simultaneous
rotations of both microscopic spinors, uniform in all four large spins.
The linear term is 2t times the pi rotation, fixing the generator. -/
theorem cayley (i t h:R) (ii:i*i= -1) (norm:(1+t^2)*h=1) (j:Leg) (P:Axis) (m:Leg→Nat) (F:Base R→R)
 (hh:sep F) (z:Twin R):
 (1+t^2)*orbit m j F z (linearFrame ((1-t^2)*h) (2*t*h) (pauli i P))=
 (1-t^2)*lift m F z+2*t*orbit m j F z (pauli i P):=by
 have N:((1-t^2)*h)^2+(2*t*h)^2=1:=by
   calc _=((1+t^2)*h)^2:=by grind
        _=_:=by rw [norm];grind
 rw [arc i _ _ ii N _ _ _ _ hh]
 calc _=((1+t^2)*h)*((1-t^2)*lift m F z+2*t*orbit m j F z (pauli i P)):=by grind
      _=_:=by rw [norm];grind
#print axioms cayley
#print axioms base_linear
end LQG.Geometry.DressedCollectiveGenerator
