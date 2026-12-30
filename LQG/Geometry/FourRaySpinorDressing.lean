import LQG.Geometry.ComplexFrameProjection
import LQG.Geometry.SchwingerShapeReduction
/-! Exact eight-face magnetic injection: each of four external legs is
replaced by two parallel-ray legs, with independently arbitrarily large
spins ((m+1)/2,m/2). Their common SL(2) action is exactly spin 1/2 on
the injected sector. Not a statement about eight generic tangents. -/
namespace LQG.Geometry.FourRaySpinorDressing
open Lean.Grind Std
open LQG.Geometry.SchwingerShapeReduction (Leg)
open LQG.Geometry.CoherentMatchingTensor (Spinor bracket)
open LQG.Geometry.ComplexFrameProjection (Frame det act det_transform smul local_scale)
variable {R:Type} [CommRing R]
abbrev Base (R:Type):=Leg→Spinor R
abbrev Twin (R:Type):=Leg→Bool→Spinor R
def product (f:Leg→R):R:=f .a*f .b*f .c*f .d
def light (z:Twin R):Base R:=fun j=>z j false
def weight (m:Leg→Nat) (z:Twin R):R:=product fun j=>bracket (z j false) (z j true)^m j
def lift (m:Leg→Nat) (F:Base R→R) (z:Twin R):R:=weight m z*F (light z)
def transform (s:Leg→Frame R) (z:Base R):Base R:=fun j=>act (s j) (z j)
def both (s:Leg→Frame R) (z:Twin R):Twin R:=fun j i=>act (s j) (z j i)
theorem covariant (m:Leg→Nat) (s:Leg→Frame R) (unit:∀j,det (s j)=1) (F:Base R→R) (z:Twin R):
 lift m F (both s z)=lift m (fun x=>F (transform s x)) z:=by
 simp only [lift,weight,product,both,det_transform,unit,Semiring.one_mul];rfl
def U (z:Base R):=bracket (z .a) (z .b)*bracket (z .c) (z .d)
def V (z:Base R):=bracket (z .a) (z .c)*bracket (z .b) (z .d)
def state (p q:R) (z:Base R):=p*U z+q*V z
def scales (l r:Leg→R) (z:Twin R):Twin R:=fun j i=>smul (if i then r j else l j) (z j i)
theorem scales_state (p q:R) (l:Leg→R) (u:Base R):
 state p q (fun j=>smul (l j) (u j))=product l*state p q u:=by
 simp only [state,U,V,local_scale,product];grind
/-- Actual eight physical homogeneities, not an ungraded embedding. -/
theorem degree (m:Leg→Nat) (p q:R) (l r:Leg→R) (z:Twin R):
 lift m (state p q) (scales l r z)=product (fun j=>l j^(m j+1)*r j^m j)*lift m (state p q) z:=by
 have S:state p q (light (scales l r z))=product l*state p q (light z):=scales_state p q l _
 unfold lift;rw [S]
 simp only [weight,product,scales,Bool.false_eq_true,ite_false,ite_true,local_scale,CommSemiring.mul_pow,Semiring.pow_succ];grind

def v (a b:R):Spinor R:=fun i=>if i then b else a
def source (t:R):Twin R
 | .a,false=>v 1 0 | .a,true=>v 0 1
 | .b,false=>v 0 1 | .b,true=>v (-1) 0
 | .c,false=>v 1 1 | .c,true=>v 0 1
 | .d,false=>v 1 t | .d,true=>v 0 1
theorem br_v (x y z w:R):bracket (v x y) (v z w)=x*w-y*z:=by rfl
theorem read (m:Leg→Nat) (p q t:R):lift m (state p q) (source t)=p*(t-1)-q:=by
 have one (k:Nat):(1:R)^k=1:=Semiring.one_pow _
 have w (j:Leg):bracket (source t j false) (source t j true)=1:=by cases j <;> simp only [source,br_v] <;> grind
 have ww:weight m (source t)=1:=by simp only [weight,product,w,one];grind
 simp only [lift,ww,state,U,V,light,source,br_v];grind
theorem injective (m:Leg→Nat) (p q:R) (van:∀z,lift m (state p q) z=0):p=0 ∧ q=0:=by
 have x:=van (source 0);have y:=van (source 1);rw [read] at x y;grind
def invariant (F:Base R→R):Prop:=∀g:Frame R,det g=1→∀z,F (transform (fun _=>g) z)=F z
theorem physical_singlet (m:Leg→Nat) (p q:R) (s:Frame R) (ok:det s=1) (z:Twin R):
 lift m (state p q) (both (fun _=>s) z)=lift m (state p q) z:=by
 rw [covariant m _ (fun _=>ok)];simp only [lift,state,U,V,transform,det_transform,ok];grind

/-- Any word in local determinant-one shifts and their fixed linear
combinations commutes with this injection. This includes the exact
finite-difference version of E,F on the spin-half sector. -/
inductive Word (R:Type) [CommRing R]
 | ident
 | shift (g:Leg→Frame R) (ok:∀j,det (g j)=1)
 | lin (p q:R) (a b:Word R)
 | comp (a b:Word R)
def baseWord : Word R→(Base R→R)→Base R→R
 | .ident,F=>F | .shift g _,F=>fun z=>F (transform g z)
 | .lin p q a b,F=>fun z=>p*baseWord a F z+q*baseWord b F z
 | .comp a b,F=>baseWord a (baseWord b F)
def twinWord : Word R→(Twin R→R)→Twin R→R
 | .ident,F=>F | .shift g _,F=>fun z=>F (both g z)
 | .lin p q a b,F=>fun z=>p*twinWord a F z+q*twinWord b F z
 | .comp a b,F=>twinWord a (twinWord b F)
theorem all_words (m:Leg→Nat) (w:Word R) (F:Base R→R):
 twinWord w (lift m F)=lift m (baseWord w F):=by
 induction w generalizing F with
 | ident=>rfl
 | shift g h=>funext z;exact covariant m g h F z
 | lin p q a b ha hb=>funext z;simp only [twinWord,baseWord,ha,hb,lift];grind
 | comp a b ha hb=>simp only [twinWord,baseWord,hb,ha]
#print axioms all_words
#print axioms degree
#print axioms injective
end LQG.Geometry.FourRaySpinorDressing
