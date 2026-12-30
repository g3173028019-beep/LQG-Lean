import LQG.Geometry.ComplexFrameProjection
import LQG.Geometry.PacketRelabeling
import LQG.Geometry.VolumeEigenChannel
/-! Overlap of *actual magnetic Haar singlets* with their complex
conjugates. A labelled regular tetrahedron, independently of common spin
size k/2, has a threefold symmetry. The two handed coherent states
are exactly orthogonal for k=1 or 2 modulo 3. No recoupling approximation,
asymptotic estimate or identification of a volume eigenvector. -/
namespace LQG.Geometry.TetraChiralSelection
open Lean.Grind Std
open LQG.Geometry.CoherentMatchingTensor LQG.Geometry.ComplexFrameProjection
open LQG.Geometry.PacketRelabeling (perm_sites)
open LQG.Geometry.VolumeEigenChannel (cancelF)
inductive Face | pole | a | b | c deriving DecidableEq
open Face
def next : Face→Face | pole=>pole | a=>b | b=>c | c=>a
def labels : Nat→List Face | 0=>[] | n+1=>pole::a::b::c::labels n
theorem rotate_labels (n:Nat):((labels n).map next).Perm (labels n) := by
 induction n with
 | zero=>exact .nil
 | succ n ih=>
   change (pole::b::c::a::(labels n).map next).Perm (pole::a::b::c::labels n)
   apply List.Perm.cons
   exact ((List.Perm.cons b (.swap a c _)).trans (.swap a b _)).trans (.cons a (.cons b (.cons c ih)))
variable {R:Type} [Field R]
def height (w t:R):Face→R | pole=>0 | a=>t | b=>w*t | c=>w*w*t
def spin (w t:R) (i:Face):Spinor R:=fun h=>if h then height w t i else 1
def chiral (w t:R) (k:Nat):R:=polarized (spin w t) (spin w t) (2*k) (labels k)
theorem height_cov (w t:R) (u:w*w*w=1) (p:Face):height w t (next p)=w*height w t p := by
 cases p <;> simp [height,next] <;> grind

def bondSq (w t:R) (p q:Face):R:=bracket (spin w t p) (spin w t q)*bracket (spin w t p) (spin w t q)
theorem rotate_bond (w t:R) (u:w*w*w=1) (p q:Face):
 bondSq w t (next p) (next q)=(w*w)*bondSq w t p q := by
 simp only [bondSq,bracket,spin,ite_true,ite_false,height_cov _ _ u];grind
theorem ones {A:Type} (s:List A):scaled (fun _=>(1:R)) s=1 := by
 induction s with | nil=>rfl | cons x s ih=>simp only [scaled,List.map_cons,List.prod_cons] at *;grind
theorem uniform {A:Type} (f:A→A→R) (x:R) (n:Nat) (s:List A):
 haf (fun p q=>x*f p q) n s=x^n*haf f n s := by
 have eq:=haf_scaled f (fun _=>(1:R)) x n s
 simpa only [Semiring.mul_one,ones] using eq
theorem phase (w t:R) (u:w*w*w=1) (k:Nat):
 chiral w t k=(w*w)^(2*k)*chiral w t k := by
 have pe:=rotate_labels k
 have h:=perm_sites (R:=R) (2*k) [] (pe.map (fun x=>tensor (spin w t x) (spin w t x)))
 change polarized (spin w t) (spin w t) _ ((labels k).map next)=chiral w t k at h
 rw [expand,haf_map] at h
 change haf (fun p q=>bondSq w t (next p) (next q)) (2*k) (labels k)=_ at h
 rw [show (fun p q=>bondSq w t (next p) (next q))=(fun p q=>(w*w)*bondSq w t p q) by funext p q;exact rotate_bond _ _ u p q,uniform] at h
 have hk:haf (bondSq w t) (2*k) (labels k)=chiral w t k:=(expand _ _ _ _).symm
 rw [hk] at h;exact h.symm

theorem square_phase (w:R) (u:w*w*w=1) (k:Nat):(w*w)^(2*k)=w^k := by
 induction k with
 | zero=>simp [Semiring.pow_zero]
 | succ k ih=>
   rw [show 2*(k+1)=2*k+1+1 by omega,Semiring.pow_succ,Semiring.pow_succ,ih,Semiring.pow_succ]
   grind
theorem period_three (w:R) (u:w*w*w=1) (k:Nat):w^(3*k)=1 := by
 induction k with
 | zero=>simp [Semiring.pow_zero]
 | succ k ih=>rw [show 3*(k+1)=3*k+1+1+1 by omega,Semiring.pow_succ,Semiring.pow_succ,Semiring.pow_succ,ih];grind
/-- chiral is the true unnormalized magnetic entry; common spinor or
projector normalization does not affect an exact zero. -/
theorem mirrored_zero (w t:R) (u:w*w*w=1) (p:w≠1) (k:Nat) (h:k%3≠0):chiral w t k=0 := by
 have ph:=phase w t u k
 rw [square_phase _ u] at ph
 have ne:w^k≠1:=by
   intro ez
   have div:=period_three w u (k/3)
   have hk:k=3*(k/3)+k%3:=by omega
   conv at ez=>lhs;rw [hk,Semiring.pow_add,div,Semiring.one_mul]
   have r:k%3=1 ∨ k%3=2:=by omega
   rcases r with h1|h2
   · rw [h1,Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul] at ez;exact p ez
   · rw [h2,Semiring.pow_succ,Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul] at ez
     exact p (by grind)
 have d:w^k-1≠0:=by intro e;apply ne;grind
 apply cancelF _ _ (w^k-1) d
 grind
#print axioms mirrored_zero
end LQG.Geometry.TetraChiralSelection
