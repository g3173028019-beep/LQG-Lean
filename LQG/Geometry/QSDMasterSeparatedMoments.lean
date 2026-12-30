import LQG.Geometry.CliffordGraspPolynomial
/- Tensor moment words for disjoint true source stars before a short old stub can
be recolored to zero. Binary allocation is sufficient inductively for five stars.
The analytic paper identifies the actual QSD branch operators with these tensor
actions on the stated depth window; this algebra does not assume all-depth gluing. -/
namespace LQG.Geometry.QSDMasterSeparatedMoments
open Lean.Grind
open LQG.Geometry.CliffordGraspPolynomial
variable {X Y R:Type} [CommRing R]
def tensor (f:X→R) (g:Y→R) (p:X×Y) : R := f p.1*g p.2
def lstar (a:Op X R) (z:X×Y→R) (p:X×Y) : R := a.run (fun x=>z (x,p.2)) p.1
def rstar (b:Op Y R) (z:X×Y→R) (p:X×Y) : R := b.run (fun y=>z (p.1,y)) p.2
def scaled (a:Op X R) (c:R) (f:X→R) : a.run (fun x=>f x*c) = fun x=>a.run f x*c := by
 have he:(fun x=>f x*c)=sc c f := by funext x;dsimp [sc];grind
 rw [he,scale]; funext x;dsimp [sc];grind
theorem left_tensor (a:Op X R) (f:X→R) (g:Y→R) :
 lstar a (tensor f g) = tensor (a.run f) g := by
 funext p;rcases p with ⟨x,y⟩; simp only [lstar,tensor,scaled]
theorem right_tensor (b:Op Y R) (f:X→R) (g:Y→R) :
 rstar b (tensor f g) = tensor f (b.run g) := by
 funext p;rcases p with ⟨x,y⟩
 change b.run (sc (f x) g) y = _
 rw [scale];rfl
def repeatMap (a:A→A) : Nat→A→A
 | 0,x => x
 | n+1,x => a (repeatMap a n x)
def word (a:Op X R) (b:Op Y R) : List Bool → (X×Y→R) → (X×Y→R)
 | [], z => z
 | true::s,z=>lstar a (word a b s z)
 | false::s,z=>rstar b (word a b s z)
theorem moments (a:Op X R) (b:Op Y R) (s:List Bool) (f:X→R) (g:Y→R):
 word a b s (tensor f g) =
 tensor (repeatMap a.run (s.count true) f) (repeatMap b.run (s.count false) g) := by
 induction s with
 | nil => rfl
 | cons i s ih =>
   cases i <;> simp [word,ih,left_tensor,right_tensor,List.count_cons,repeatMap]
/-- At depth n at most 2s+2n final arc endpoints can occur per old germ
from s double-arc pairs; 8 further fundamental slots cover internal traced
loops. When the displayed safe budget holds the old doubled spin stays positive. -/
theorem stub_survives (k s n current :Nat) (safe:2*s+2*n+8<2*k)
 (lower:2*k ≤ current + (2*s+2*n+8)) : 0<current := by omega
#print axioms moments
#print axioms stub_survives
end LQG.Geometry.QSDMasterSeparatedMoments
