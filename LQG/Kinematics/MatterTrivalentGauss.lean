import LQG.Kinematics.MatterThreeFluxPauli
/-! Obtain the anticommutator from the actual total spin Casimir of the
first two spatial edges and the independent spin at the vertex. The fourth
Gauss constraint includes the third, and only remaining, spatial edge. -/
namespace LQG.Kinematics.Matter.Trivalent
open Lean.Grind
variable {K:Type} [CommRing K]

def H (n m:K) (f:V K):V K:=fun x y z b=>
  ((n-2*x)+(m-2*y)+(if b then -1 else 1))*f x y z b
def E (f:V K):V K:=fun x y z b=>
  (x+1)*f (x+1) y z b+(y+1)*f x (y+1) z b+(if b then 0 else f x y z true)
def F (n m:K) (f:V K):V K:=fun x y z b=>
  (n-x+1)*f (x-1) y z b+(m-y+1)*f x (y-1) z b+(if b then f x y z false else 0)
def H3 (p:K) (f:V K):V K:=fun x y z b=>(p-2*z)*f x y z b
def E3 (f:V K):V K:=fun x y z b=>(z+1)*f x y (z+1) b
def F3 (p:K) (f:V K):V K:=fun x y z b=>(p-z+1)*f x y (z-1) b

def cas4 (n m:K) (f:V K):V K:=
 plus (H n m (H n m f)) (sm 2 (plus (E (F n m f)) (F n m (E f))))
theorem cas_anti (n m:K) (f:V K):
 cas4 n m f=plus (anti n m f) (sm ((n+1)^2+(m+1)^2-1) f):=by
 funext x y z b
 have x1:x+1-1=x:=by grind
 have x2:x-1+1=x:=by grind
 have y1:y+1-1=y:=by grind
 have y2:y-1+1=y:=by grind
 cases b <;> dsimp [cas4,H,E,F,anti,P,R,plus,sm] <;> simp only [x1,x2,y1,y2] <;> grind

structure Gauss (n m p:K) (f:V K):Prop where
 h:H n m f=sm (-1) (H3 p f)
 e:E f=sm (-1) (E3 f)
 l:F n m f=sm (-1) (F3 p f)
theorem h_sm (n m a:K) (f:V K):H n m (sm a f)=sm a (H n m f):=by
 funext x y z b;dsimp [H,sm];grind
theorem e_sm (a:K) (f:V K):E (sm a f)=sm a (E f):=by
 funext x y z b;cases b <;> dsimp [E,sm] <;> grind
theorem f_sm (n m a:K) (f:V K):F n m (sm a f)=sm a (F n m f):=by
 funext x y z b;cases b <;> dsimp [F,sm] <;> grind
theorem separate_h (n m p:K) (f:V K):H n m (H3 p f)=H3 p (H n m f):=by
 funext x y z b;dsimp [H,H3];grind
theorem separate_e (p:K) (f:V K):E (F3 p f)=F3 p (E f):=by
 funext x y z b;cases b <;> dsimp [E,F3] <;> grind
theorem separate_f (n m:K) (f:V K):F n m (E3 f)=E3 (F n m f):=by
 funext x y z b;cases b <;> dsimp [F,E3] <;> grind

theorem cas_gauss (n m p:K) (f:V K) (g:Gauss n m p f):
  cas4 n m f=sm (p*(p+2)) f:=by
 unfold cas4;rw [g.h,g.e,g.l,h_sm,e_sm,f_sm,separate_h,separate_e,separate_f,g.h,g.e,g.l]
 funext x y z b
 have a:z-1+1=z:=by grind
 have d:z+1-1=z:=by grind
 dsimp [sm,plus,H3,E3,F3];rw [a,d];grind
theorem anti_gauss (n m p:K) (f:V K) (g:Gauss n m p f):
 anti n m f = sm ((p+1)^2-(n+1)^2-(m+1)^2) f:=by
 have h:=cas_anti n m f;rw [cas_gauss n m p f g] at h
 funext x y z b
 have t:=congrFun (congrFun (congrFun (congrFun h x) y) z) b
 dsimp only [plus,sm] at t ⊢;grind

def heron (a b c:K):K:=((a+b)^2-c^2)*(c^2-(a-b)^2)
theorem comm_heron (n m p:K) (f:V K) (g:Gauss n m p f):
 sm (-1) (comm n m (comm n m f)) = sm (heron (n+1) (m+1) (p+1)) f:=by
 rw [comm_square,anti_gauss n m p f g,anti_sm,anti_gauss n m p f g]
 funext x y z b;dsimp only [minus,sm,heron];grind
#print axioms comm_heron
end LQG.Kinematics.Matter.Trivalent
