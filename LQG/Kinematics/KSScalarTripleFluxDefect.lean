import LQG.Kinematics.KSSurfaceFluxTensorIdentity
/-! The central triple-flux defect is the scalar background electric
flux on every finite adapted cylindrical tensor, not an independent
superselection axiom. Scaling 4^2 c²=-1 puts the generators in the
Hermitian convention F_i=(-i/4)T_i+e_i1 (hbar factors suppressed). -/
namespace LQG.Kinematics.KS
open Lean.Grind
variable {R W P:Type}[CommRing R]
abbrev Action (R W:Type):=(W→R)→W→R
def linear (A:Action R W):Prop:=∀(r s:R)(f g:W→R)(z:W),
 A (fun u=>r*f u+s*g u) z=r*A f z+s*A g z
def shift (r s:R)(A:Action R W):Action R W:=fun f z=>r*A f z+s*f z
theorem tensor_linear (K:P→Mono R)(ps:List P):linear (T K ps):=by
 intro r s f g z;rw [T_add,T_scale,T_scale]
theorem linear_comm (A B:Action R W)(a:linear A)(b:linear B):linear (comm A B):=by
 intro r s f g z
 have eA:A (fun u=>r*f u+s*g u)=(fun u=>r*A f u+s*A g u):=funext (a r s f g)
 have eB:B (fun u=>r*f u+s*g u)=(fun u=>r*B f u+s*B g u):=funext (b r s f g)
 unfold comm;rw [eA,eB,a,b];grind
theorem bracket_shift (A B:Action R W)(a:linear A)(b:linear B)(u v s t:R)(f:W→R)(z:W):
 comm (shift u s A) (shift v t B) f z=(u*v)*comm A B f z:=by
 unfold comm shift;rw [a,b];grind
def herm (g:P→Ports)(ps:List P)(c:R)(E:Axis→R)(i:Axis):Action R (Index ps):=
 shift c (E i) (rawFlux g ps i)
def extract (H:Axis→Action R W)(i:Axis)(f:W→R)(z:W):R:=
 4*comm (H (next i)) (comm (H i) (H (next i))) f z+H i f z
theorem scalar (g:P→Ports)(ps:List P)(c:R)(unit:16*(c*c)= -1)(E:Axis→R)(i:Axis)(f:Index ps→R)(z:Index ps):
 extract (herm g ps c E) i f z=E i*f z:=by
 let X:=rawFlux (R:=R) g ps i;let Y:=rawFlux (R:=R) g ps (next i)
 have lx:linear X:=tensor_linear (fun p=>edge i (g p)) ps
 have ly:linear Y:=tensor_linear (fun p=>edge (next i) (g p)) ps
 have inner:comm (herm g ps c E i) (herm g ps c E (next i))=shift (c*c) 0 (comm X Y):=by
   funext v s;rw [herm,herm,bracket_shift _ _ lx ly];dsimp [shift,X,Y];grind
 unfold extract;rw [inner,show herm g ps c E (next i)=shift c (E (next i)) Y from rfl,
   bracket_shift Y (comm X Y) ly (linear_comm X Y lx ly)]
 have orig:=triple (R:=R) g ps i f z
 change comm Y (comm X Y) f z=4*X f z at orig;rw [orig]
 change 4*(c*(c*c)*(4*X f z))+(c*X f z+E i*f z)=E i*f z
 have q:=congrArg (fun v:R=>v*(c*X f z)) unit;grind
theorem vacuum (g:P→Ports)(ps:List P)(c:R)(u:16*(c*c)= -1)(i:Axis)(f:Index ps→R)(z:Index ps):
 extract (herm g ps c (fun _=>0)) i f z=0:=by rw [scalar _ _ _ u];grind
/-- Shift on ket labels b↦b+d is the pullback b↦b-d on their wave
coefficients. All spectral differences are in the actual background
flux times the moved state, independent of its graph coefficients. -/
theorem beta_bracket {B:Type}(act:B→B)(flux:B→Axis→R)(diff:Axis→R)
 (law:∀b i,flux b i=flux (act b) i+diff i)(g:P→Ports)(ps:List P)(c:R)(u:16*(c*c)= -1)
 (f:B→Index ps→R)(i:Axis)(b:B)(z:Index ps):
 extract (herm g ps c (flux b)) i (f (act b)) z-
 extract (herm g ps c (flux (act b))) i (f (act b)) z=diff i*f (act b) z:=by
 rw [scalar _ _ _ u,scalar _ _ _ u,law b i];grind
#print axioms scalar
#print axioms beta_bracket
end LQG.Kinematics.KS
