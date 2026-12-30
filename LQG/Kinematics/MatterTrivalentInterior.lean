import LQG.Kinematics.MatterOneChannelSinglet
/-! Nonzero-volume actual physical witnesses in the interior, as opposed to
the saturated boundary. At (1/2,1/2,1/2) the two independent valence-bond
Gauss states use [12][34] and [23][14]. The matter doublet is slot 4.
Replication of an observable on the whole singlet follows from the general
operator identity and is not inferred by testing only these samples. -/
namespace LQG.Kinematics.Matter.Trivalent
open Lean.Grind
variable {K:Type} [CommRing K] [DecidableEq K]
def twoBonds (x y z:K) (b:Bool):K:=
 weight x*δ (x+y-1)*(if b then δ z else -δ (z-1))
theorem twoBonds_gauss (one:(1:K)≠0):Gauss 1 1 1 (twoBonds:V K):=by
 constructor
 · funext x y z b
   have t:=δ_mul (x+y-1);have a:=δ_mul z;have d:=δ_mul (z-1)
   cases b <;> dsimp [H,H3,sm,twoBonds] <;> grind
 · funext x y z b
   have hx:=shift_up one x;have t:=δ_mul (x+y)
   have a:=δ_mul z;have d:=δ_mul (z+1)
   cases b <;> dsimp [E,E3,sm,twoBonds] <;> grind
 · funext x y z b
   have hx:=shift_down one x;have t:=δ_mul (x+y-2)
   have a:=δ_mul (z-1);have d:=δ_mul (z-2)
   cases b <;> dsimp [F,F3,sm,twoBonds] <;> grind

def cycle (f:V K):V K:=fun x y z b=>f y z x b
theorem cyclic_gauss (n:K) (f:V K) (g:Gauss n n n f):Gauss n n n (cycle f):=by
 constructor
 · funext x y z b;have t:=congrFun (congrFun (congrFun (congrFun g.h y) z) x) b
   dsimp [H,H3,cycle,sm] at t ⊢;grind
 · funext x y z b;have t:=congrFun (congrFun (congrFun (congrFun g.e y) z) x) b
   dsimp [E,E3,cycle,sm] at t ⊢;grind
 · funext x y z b;have t:=congrFun (congrFun (congrFun (congrFun g.l y) z) x) b
   dsimp [F,F3,cycle,sm] at t ⊢;grind

theorem independent (one:(1:K)≠0) (a c:K)
 (h:plus (sm a (twoBonds:V K)) (sm c (cycle twoBonds))=sm 0 twoBonds):
 a=0 ∧ c=0:=by
 have f:=congrFun (congrFun (congrFun (congrFun h 0) 1) 1) false
 have g:=congrFun (congrFun (congrFun (congrFun h 1) 1) 0) false
 dsimp [sm,plus,cycle,twoBonds,weight,δ] at f g;grind

theorem regular_contrast (i:K) (ii:i*i= -1) (one:(1:K)≠0):
 sat (0:K) 0 3 false=1 ∧ twoBonds (0:K) 1 0 true=1 ∧
 sm 16 (grasp4 i 1 1 1 (grasp4 i 1 1 1 twoBonds))=sm (48:K) twoBonds:=by
 refine ⟨sat_nonzero,?_,?_⟩
 · dsimp [twoBonds,weight,δ];grind
 · rw [equal_geometric_spins i 1 ii twoBonds (twoBonds_gauss one)]
   funext x y z b;dsimp [sm];grind
#print axioms twoBonds_gauss
#print axioms independent
#print axioms regular_contrast
end LQG.Kinematics.Matter.Trivalent
