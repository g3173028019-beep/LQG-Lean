import LQG.Kinematics.PolymerClusterMultipoles
/-! Entire neutral cluster in three actual spatial dimensions, not
just a single link. Its leading critical Gaussian covariance depends
only on the *vector* charge dipole. Include the exact finite-r remainder,
so no equality is claimed between the approximating measures. -/
namespace LQG.Kinematics.Polymer.Spatial.Cluster
open Lean.Grind Matter.Detours.Rig
variable {R T:Type} [CommRing R]
theorem two_scale (l:List T)(r:R)(f:T→T→R):double l (fun a b=>r*f a b)=r*double l f:=by
 unfold double;simp only [fold_mul]
theorem two_sub (l:List T)(f g:T→T→R):double l (fun a b=>f a b-g a b)=double l f-double l g:=by
 unfold double;simp only [Polymer.Window.Weyl.fold_sub]
def d2 (v:T→Fin 3→R)(a b:T):R:=
 (v a 0-v b 0)*(v a 0-v b 0)+(v a 1-v b 1)*(v a 1-v b 1)+(v a 2-v b 2)*(v a 2-v b 2)
def firstQ (l:List T)(q z:T→R):R:=fold l (fun x=>q x*z x)
def secondQ (l:List T)(q z:T→R):R:=fold l (fun x=>q x*(z x*z x))
theorem one_distance (l:List T)(q z:T→R):
 double l (fun a b=>q a*q b*((z a-z b)*(z a-z b)))=
 2*(fold l q*secondQ l q z-firstQ l q z*firstQ l q z):=by
 rw [double_congr l _ (fun a b=>(q a*(z a*z a))*q b+q a*(q b*(z b*z b))-
   2*((q a*z a)*(q b*z b))) (fun a b=>by grind),two_sub,double_plus,two_scale,separate,separate,separate]
 dsimp [secondQ,firstQ];grind
def dipole2 (l:List T)(q:T→R)(v:T→Fin 3→R):R:=
 firstQ l q (fun a=>v a 0)*firstQ l q (fun a=>v a 0)+
 firstQ l q (fun a=>v a 1)*firstQ l q (fun a=>v a 1)+
 firstQ l q (fun a=>v a 2)*firstQ l q (fun a=>v a 2)
theorem neutral_distance (l:List T)(q:T→R)(v:T→Fin 3→R)(neutral:fold l q=0):
 double l (fun a b=>q a*q b*d2 v a b)= -2*dipole2 l q v:=by
 let f (n:Fin 3)(a b:T):R:=q a*q b*((v a n-v b n)*(v a n-v b n))
 rw [double_congr l _ (fun a b=>f 0 a b+f 1 a b+f 2 a b) (fun a b=>by dsimp [f,d2];grind),
   double_plus,double_plus]
 have e (n:Fin 3):double l (f n)= -2*(firstQ l q (fun a=>v a n)*firstQ l q (fun a=>v a n)):=by
   have eq:=one_distance l q (fun a=>v a n);rw [neutral] at eq;dsimp [f];grind
 rw [e,e,e];dsimp [dipole2];grind
/-- 6 Q − 2H |Σℓv|² is exactly the genuine signed finite-distance
Taylor remainder. C_r(s_ij)=C0−H|v_i−v_j|²/6+O(r²) at x=X+r²v.
No cancellation of absolute remainders for mixed-sign charges is assumed. -/
theorem cluster_remainder (l:List T)(q:T→R)(v:T→Fin 3→R)(H C0:R)(K:T→T→R)(neutral:fold l q=0):
 6*double l (fun a b=>q a*q b*K a b)-2*H*dipole2 l q v=
 double l (fun a b=>q a*q b*(6*K a b-6*C0+H*d2 v a b)):=by
 symm
 rw [double_congr l _ (fun a b=>6*(q a*q b*K a b)- (6*C0)*(q a*q b)+H*(q a*q b*d2 v a b))
     (fun a b=>by grind),double_plus,two_sub,two_scale,two_scale,two_scale,separate,neutral,neutral_distance l q v neutral]
 grind
#print axioms neutral_distance
#print axioms cluster_remainder
end LQG.Kinematics.Polymer.Spatial.Cluster
