import Std
/-! Angular Schwinger law for the massless 3+1 scalar vacuum with a
Gaussian smearing e^{-r²|k|²} in its covariance. Only continuous
elementary integrands on [0,1] occur, so linearity never implicitly
assumes integrability of arbitrary function sums. -/
namespace LQG.Kinematics.Polymer.Spatial.Heat
open Lean.Grind
inductive Test (R:Type)
 | c (a:R) | u | add (f g:Test R) | scale (a:R)(f:Test R) | mul (f g:Test R) | negExp (f:Test R)
variable {R:Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def value (E:R→R)(t:R):Test R→R
 | .c a=>a | .u=>t | .add f g=>value E t f+value E t g | .scale a f=>a*value E t f
 | .mul f g=>value E t f*value E t g | .negExp f=>E (value E t f)
def u2:Test R:=.mul .u .u
def u4:Test R:=.mul u2 u2
def v:Test R:=.add (.c 1) (.scale (-1) u2)
def v2:Test R:=.mul v v
def loss (ρ:R):Test R:=.add (.c 1) (.scale (-1) (.negExp (.scale ρ v)))
/-- Lebesgue integration on [0,1]. Its two elementary polynomial
moments are included explicitly, not any estimate on a field covariance. -/
structure Angular (E:R→R) where
 avg:Test R→R
 const:∀a,avg (.c a)=a
 add:∀f g,avg (.add f g)=avg f+avg g
 scal:∀a f,avg (.scale a f)=a*avg f
 order:∀f g,(∀u,0≤u→u≤1→value E u f≤value E u g)→avg f≤avg g
 quadratic:3*avg u2=1
 quartic:5*avg u4=1
variable {E:R→R}(A:Angular E)
theorem ext (f g:Test R)(eq:∀u: R,0≤u→u≤1→value E u f=value E u g):A.avg f=A.avg g:=by
 have a:=A.order f g (fun u h k=>by rw [eq u h k];grind)
 have b:=A.order g f (fun u h k=>by rw [eq u h k];grind);grind
theorem moments : 3*A.avg v=2 ∧ 15*A.avg v2=8:=by
 have a:=A.quadratic;have b:=A.quartic
 have q:A.avg v2=A.avg (.add (.add (.c 1) (.scale (-2) u2)) u4):=by
   apply ext;intro u _ _;dsimp [value,u4,u2,v,v2];grind
 rw [q,A.add,A.add,A.const,A.scal];unfold v;rw [A.add,A.const,A.scal];grind
theorem weight (u:R)(hu:0≤u)(gu:u≤1):0≤1-u*u ∧ 1-u*u≤1:=by
 have h:=OrderedRing.mul_nonneg (show 0≤1-u by grind) (show 0≤1+u by grind)
 have k:=OrderedRing.mul_nonneg hu hu;grind
/-- E(x)=exp(−x) on x≥0. The bounds follow from the usual exponential
support line and the quadratic Taylor estimate with signed remainder. -/
structure ExponentialBounds (E:R→R) where
 nonneg:∀x,0≤x→0≤1-E x
 upper:∀x,0≤x→1-E x≤x
 taylor:∀x,0≤x→2*x-x*x≤2*(1-E x)
 inverse:∀x,0≤x→x≤(1+x)*(1-E x)
theorem covariance_bounds (B:ExponentialBounds E)(ρ:R)(hρ:0≤ρ):
 let D:=A.avg (loss ρ)
 0≤D ∧ 3*D≤2*ρ ∧ 10*ρ-4*ρ*ρ≤15*D ∧ 2*ρ≤3*(1+ρ)*D:=by
 have mom:=moments A
 have z:=A.order (.c 0) (loss ρ) (by
   intro u hu ku;have w:=weight u hu ku;dsimp [value,loss,v,u2]
   have q:=B.nonneg _ (OrderedRing.mul_nonneg hρ w.1);grind)
 have h:=A.order (loss ρ) (.scale ρ v) (by
   intro u hu ku;have w:=weight u hu ku;dsimp [value,loss,v,u2]
   have q:=B.upper _ (OrderedRing.mul_nonneg hρ w.1);grind)
 have l:=A.order (.add (.scale (2*ρ) v) (.scale (-(ρ*ρ)) v2)) (.scale 2 (loss ρ)) (by
   intro u hu ku;have w:=weight u hu ku;dsimp [value,loss,v2,v,u2]
   have q:=B.taylor _ (OrderedRing.mul_nonneg hρ w.1);grind)
 have g:=A.order (.scale ρ v) (.scale (1+ρ) (loss ρ)) (by
   intro u hu ku;have w:=weight u hu ku
   let x:=ρ*(1-u*u);have xn:0≤x:=OrderedRing.mul_nonneg hρ w.1
   have sx:0≤ρ-x:=by have q:=OrderedRing.mul_nonneg hρ (show 0≤1-(1-u*u) by grind);dsimp [x];grind
   have d:=B.inverse x xn;have f:=OrderedRing.mul_nonneg sx (B.nonneg x xn)
   dsimp [value,loss,v,u2];change ρ*(1+ -1*(u*u))≤(1+ρ)*(1+ -1*E (ρ*(1+ -1*(u*u))))
   have eq:ρ*(1+ -1*(u*u))=x:=by dsimp [x];grind
   rw [eq];grind)
 rw [A.const] at z;rw [A.scal] at h;rw [A.add,A.scal,A.scal,A.scal] at l;rw [A.scal,A.scal] at g
 change 0≤A.avg (loss ρ) ∧ _;constructor
 · exact z
 · obtain ⟨m1,m2⟩:=mom
   have x1:3*(ρ*A.avg v)=2*ρ:=by rw [←m1];grind
   have x2:15*(2*ρ*A.avg v+ -(ρ*ρ)*A.avg v2)=20*ρ-8*ρ*ρ:=by
     calc 15*(2*ρ*A.avg v+ -(ρ*ρ)*A.avg v2)=10*ρ*(3*A.avg v)-(ρ*ρ)*(15*A.avg v2):=by grind
          _=20*ρ-8*ρ*ρ:=by rw [m1,m2];grind
   have y:=OrderedRing.mul_nonneg (show (0:R)≤15 by grind) (show 0≤2*A.avg (loss ρ)-(2*ρ*A.avg v+ -(ρ*ρ)*A.avg v2) by grind)
   constructor
   · grind
   · constructor <;> grind
#print axioms moments
#print axioms covariance_bounds
end LQG.Kinematics.Polymer.Spatial.Heat
