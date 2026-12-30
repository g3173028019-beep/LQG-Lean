import LQG.Kinematics.MatterThreeFluxInvariant
/-! Exact spatial three-grasp at a fermionic trivalent vertex. No tangent
is assigned to the matter doublet. For J_z=H/2, J_x=(E+F)/2,
J_y=(E-F)/(2i), the following coefficients are exactly those in
4i J1·(J2×J3); all three spatial factors are magnetic generators. -/
namespace LQG.Kinematics.Matter.Trivalent
open Lean.Grind
variable {K:Type} [CommRing K]
/-- coefficient of the third spatial H. -/
def A (n m:K) (f:V K):V K:=fun x y z b=>
 (n-x+1)*(y+1)*f (x-1) (y+1) z b-(x+1)*(m-y+1)*f (x+1) (y-1) z b
/-- coefficient of the third spatial E. -/
def B (n m:K) (f:V K):V K:=fun x y z b=>
 (n-2*x)*(m-y+1)*f x (y-1) z b-(n-x+1)*(m-2*y)*f (x-1) y z b
/-- coefficient of the third spatial F. -/
def C (n m:K) (f:V K):V K:=fun x y z b=>
 (x+1)*(m-2*y)*f (x+1) y z b-(n-2*x)*(y+1)*f x (y+1) z b

def cross (n m:K) (h e l:V K):V K:=plus (A n m h) (plus (B n m e) (C n m l))
def q4i (n m p:K) (f:V K):V K:=cross n m (H3 p f) (E3 f) (F3 p f)
def grasp4 (i n m p:K) (f:V K):V K:=sm (-i) (q4i n m p f)
theorem cubic_pauli (n m:K) (f:V K):
 comm n m f=sm 4 (cross n m (H n m f) (E f) (F n m f)):=by
 funext x y z b
 have a:x-1+1=x:=by grind
 have d:x+1-1=x:=by grind
 have l:y-1+1=y:=by grind
 have r:y+1-1=y:=by grind
 cases b <;> dsimp [comm,P,R,sm,minus,cross,plus,A,B,C,H,E,F] <;> simp only [a,d,l,r] <;> grind

theorem weak_grasp (n m p:K) (f:V K) (g:Gauss n m p f):
 comm n m f=sm (-4) (q4i n m p f):=by
 rw [cubic_pauli,g.h,g.e,g.l]
 funext x y z b;dsimp only [sm,cross,q4i,plus,A,B,C];grind
theorem spatial_sm (n m p a:K) (f:V K):q4i n m p (sm a f)=sm a (q4i n m p f):=by
 funext x y z b;dsimp [q4i,cross,H3,E3,F3,plus,A,B,C,sm];grind

/-- Write n,m,p for twice the three gravitational spins. On every actual
Gauss state with one fermion, 256 (J1·(J2×J3))² equals
((n+m+2)²-(p+1)²)((p+1)²-(n-m)²). Equivalently Q² is the squared
Euclidean area of the triangle with side lengths j_e+1/2. -/
theorem spatial_heron (i n m p:K) (ii:i*i= -1) (f:V K) (g:Gauss n m p f):
 sm 16 (grasp4 i n m p (grasp4 i n m p f))=sm (heron (n+1) (m+1) (p+1)) f:=by
 have h:=comm_heron n m p f g
 rw [weak_grasp n m p _ (comm_invariant n m p f g),weak_grasp n m p f g,spatial_sm] at h
 unfold grasp4;rw [spatial_sm]
 funext x y z b;have w:=congrFun (congrFun (congrFun (congrFun h x) y) z) b
 dsimp only [sm] at w ⊢;grind
theorem equal_geometric_spins (i n:K) (ii:i*i= -1) (f:V K) (g:Gauss n n n f):
 sm 16 (grasp4 i n n n (grasp4 i n n n f))=sm (3*(n+1)^4) f:=by
 rw [spatial_heron i n n n ii f g];funext x y z b;dsimp [sm,heron];grind
#print axioms cubic_pauli
#print axioms spatial_heron
end LQG.Kinematics.Matter.Trivalent
