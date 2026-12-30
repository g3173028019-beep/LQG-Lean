import LQG.Kinematics.MatterTrivalentSpatialVolume
/-! Three gravitational germs with spins (s,1/2,1/2) and a
marked external spin s *without* a spatial tangent. Slots 1,2,4
are now the true spatial actions. Their cubic is computed, not
silently identified with the fourth nongeometric charge. -/
namespace LQG.Kinematics.Matter.Trivalent.Marked
open Lean.Grind
open LQG.Kinematics.Matter.Trivalent
variable {K:Type}[CommRing K]
def h4 (f:V K):V K:=fun x y z b=>(if b then -1 else 1)*f x y z b
def e4 (f:V K):V K:=fun x y z b=>if b then 0 else f x y z true
def l4 (f:V K):V K:=fun x y z b=>if b then f x y z false else 0
def cubic (n m:K)(f:V K):V K:=cross n m (h4 f) (e4 f) (l4 f)
/-- The cross of the first two angular momenta against their sum
vanishes including ordering terms, before imposing Gauss. -/
theorem no_repeated (n m:K)(f:V K):
 cross n m (H n m f) (E f) (F n m f)=cubic n m f:=by
 funext x y z b
 have a:x-1+1=x:=by grind
 have d:x+1-1=x:=by grind
 have l:y-1+1=y:=by grind
 have r:y+1-1=y:=by grind
 cases b <;>dsimp [cubic,cross,A,B,C,H,E,F,h4,e4,l4,plus] <;>simp only [a,d,l,r] <;>grind
theorem physical_commutator (n m:K)(f:V K):comm n m f=sm 4 (cubic n m f):=by
 rw [cubic_pauli,no_repeated]
theorem scale (n m k:K)(f:V K):cubic n m (sm k f)=sm k (cubic n m f):=by
 funext x y z b
 cases b <;>dsimp [cubic,cross,A,B,C,h4,e4,l4,plus,sm] <;>grind
def grasp4 (i n:K)(f:V K):V K:=sm (-i) (cubic n 1 f)
/-- n=2s; grasp4 = 4Q for the three spatial edges, hence
 Q² = n(n+2)/16 = s(s+1)/4 on the *entire* charged Gauss fibre. -/
theorem threshold_volume (i n:K)(ii:i*i= -1)(f:V K)(g:Gauss n 1 n f):
 sm 16 (grasp4 i n (grasp4 i n f))=sm (16*n*(n+2)) f:=by
 have h:=comm_heron n 1 n f g
 rw [physical_commutator,physical_commutator,scale] at h
 unfold grasp4;rw [scale]
 funext x y z b
 have t:=congrFun (congrFun (congrFun (congrFun h x) y) z) b
 dsimp only [sm,heron] at t ⊢
 grind
#print axioms no_repeated
#print axioms physical_commutator
#print axioms threshold_volume
end LQG.Kinematics.Matter.Trivalent.Marked
