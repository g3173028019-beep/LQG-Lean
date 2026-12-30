import LQG.Kinematics.ClosedCarrierDeckGroup
import Std.Tactic
/-! Uniqueness of the carrier for a purely serial edge subdivision.
Real inserted bivalent vertex frames act freely and transitively on
the pieces of a fixed path holonomy when the two endpoints are held
fixed. A bounded holonomy-multiplication module embedding is consequently
a pullback times its vacuum; bare isometry alone leaves a phase. -/
namespace LQG.Kinematics.BivalentVacuum
open LQG.Kinematics.ClosedCarrier
variable {G:Type}[One G][Mul G][Inv G][Laws G]
def accum (a:Nat→G):Nat→G | 0=>1 | k+1=>accum a k*a k
def move (f a:Nat→G)(k:Nat):G:=f k*a k*(f (k+1))⁻¹
theorem moved_accum (f a:Nat→G)(k:Nat):
 accum (move f a) k=f 0*accum a k*(f k)⁻¹:=by
 induction k with
 | zero=>dsimp [accum];simp only [Laws.unitR,Laws.inverseR]
 | succ k ih=>
  dsimp only [accum];rw [ih];dsimp only [move];simp only [Laws.assoc,inv_left]
def frame (a b:Nat→G)(k:Nat):G:=(accum b k)⁻¹*accum a k
theorem aligns (a b:Nat→G)(k:Nat):move (frame a b) a k=b k:=by
 dsimp only [move,frame,accum]
 simp only [inv_mul,inv_inv,Laws.assoc,inv_right,inv_left]
theorem old_iff (a b:Nat→G)(n:Nat):
 accum a n=accum b n ↔ ∃f:Nat→G,f 0=1 ∧ f n=1 ∧ ∀k<n,move f a k=b k:=by
 constructor
 · intro h;exact ⟨frame a b,by dsimp [frame,accum];rw [Laws.inverseL],
   by dsimp [frame];rw [h,Laws.inverseL],fun k _=>aligns a b k⟩
 · rintro ⟨f,l,r,m⟩
   have e:∀ j≤n,accum (move f a) j=accum b j:=by
    intro j hj;induction j with
    | zero=>rfl
    | succ j ih=>dsimp only [accum];rw [ih (by omega),m j (by omega)]
   simpa only [moved_accum,l,r,inv_unit,Laws.unitL,Laws.unitR] using e n (Nat.le_refl _)
def representative (x:G):Nat→G | 0=>x | _+1=>1
theorem representative_total (x:G)(n:Nat):accum (representative x) (n+1)=x:=by
 induction n with | zero=>dsimp [accum,representative];rw [Laws.unitL]
                  | succ n ih=>change accum (representative x) (n+1)*1=x;rw [ih,Laws.unitR]
theorem all_invariant {V:Type}(n:Nat)(F:(Nat→G)→V)
 (invariant:∀a b, (∃f:Nat→G,f 0=1 ∧ f (n+1)=1 ∧ ∀k<n+1,move f a k=b k)→F a=F b):
 ∃u:G→V,∀a,F a=u (accum a (n+1)):=by
 refine ⟨fun x=>F (representative x),?_⟩;intro a
 apply invariant
 apply (old_iff ..).mp
 rw [representative_total]
open Lean.Grind
variable {R:Type}[CommRing R]
theorem module_vacuum {X E:Type}(p:E→X)(J:(X→R)→E→R)
 (comm:∀f h:X→R,J (fun x=>f x*h x)=fun e=>f (p e)*J h e):
 ∀f e,J f e=f (p e)*J (fun _=>1) e:=by
 intro f e;have h:=congrFun (comm f (fun _=>1)) e
 have eq:(fun x=>f x*1)=f:=by funext x;grind
 rw [eq] at h;exact h
#print axioms old_iff
#print axioms all_invariant
#print axioms module_vacuum
end LQG.Kinematics.BivalentVacuum
