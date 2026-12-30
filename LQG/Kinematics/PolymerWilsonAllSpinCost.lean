import LQG.Kinematics.PolymerWilsonOptimalReferences
/-! Higher spins and arbitrary magnetic/spectator multiplicity cannot
lower the geometric cost of resolving a private subarc. This layer is
the finite Peter–Weyl *spectral inequality*, separate from identifying
the Schur Gram coefficients with the concrete SU(2) Haar integral. -/
namespace LQG.Kinematics.PetalOrientation.WilsonReference.Copy.AllSpin
open Lean.Grind
open Flux (Port)
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def num (R:Type) [CommRing R]:Nat→R | 0=>0 | n+1=>num R n+1
theorem num_nn (n:Nat):0≤num R n:=by induction n with | zero=>dsimp [num];grind | succ n h=>dsimp [num];grind
theorem num_add (m n:Nat):num R (m+n)=num R m+num R n:=by
 induction n with | zero=>dsimp [num];grind | succ n h=>dsimp [num];rw [h];grind
theorem num_order (m n:Nat)(lower:m≤n):num R m≤num R n:=by
 obtain ⟨k,eq⟩:=Nat.exists_eq_add_of_le lower
 rw [eq,num_add];have t:=num_nn (R:=R) k;grind
/-- area in units of 8π|γ| l_P², n=2j. -/
structure PositiveSpectrum (R:Type) [CommRing R] [LE R] where
 a:Nat→R
 nn:∀n,0≤a n
 eigen:∀n,4*a n*a n=num R n*(num R n+2)
theorem vacuum_cost (S:PositiveSpectrum R):S.a 0=0:=by
 have x:=S.eigen 0;dsimp [num] at x;grind
theorem ordered (S:PositiveSpectrum R)(m n:Nat)(h:m≤n):S.a m≤S.a n:=by
 have nm:=num_nn (R:=R) m;have nn:=num_nn (R:=R) n
 have d:=num_order (R:=R) m n h
 have p:=OrderedRing.mul_nonneg (show 0≤num R n-num R m by grind) (show 0≤num R m+num R n+2 by grind)
 have a:=S.eigen m;have b:=S.eigen n;have nn1:=S.nn m;have nn2:=S.nn n
 by_cases k:S.a m≤S.a n
 · exact k
 · have bad:=OrderedRing.mul_pos (show 0<S.a m-S.a n by grind) (show 0<S.a m+S.a n by grind);grind
structure Row (R:Type) where
 spin:Port→Nat
 weight:R
/-- Duplicate spin labels are allowed: rows may differ by magnetic
indices, a boundary intertwiner, or matter spectator data. -/
def grade (k:Nat)(q:Row R):Prop:=∀p,q.spin p=0 ∨ k≤q.spin p
def miss (q:Row R)(p:Port):R:=if q.spin p=0 then q.weight else 0
def erased (q:Row R):R:=if q.spin .a=0 ∧ q.spin .b=0 ∧ q.spin .c=0 then q.weight else 0
def area (S:PositiveSpectrum R)(q:Row R):R:=q.weight*(S.a (q.spin .a)+S.a (q.spin .b)+S.a (q.spin .c))
theorem each (S:PositiveSpectrum R)(k:Nat)(q:Row R)(p:Port)(wp:0≤q.weight)(ok:grade k q):
 S.a k*(q.weight-miss q p)≤q.weight*S.a (q.spin p):=by
 by_cases zero:q.spin p=0
 · rw [miss,if_pos zero,zero,vacuum_cost];grind
 · have h:k≤q.spin p:=by have e:=ok p;grind
   have d:=ordered S k (q.spin p) h
   have nn:=OrderedRing.mul_nonneg wp (show 0≤S.a (q.spin p)-S.a k by grind)
   rw [miss,if_neg zero];grind
open LQG.Kinematics.Matter.Detours.Rig
theorem lower (S:PositiveSpectrum R)(k:Nat)(L:List (Row R))
 (wp:∀q∈L,0≤q.weight)(ok:∀q∈L,grade k q):
 S.a k*(3*fold L Row.weight-(fold L (fun q=>miss q .a)+fold L (fun q=>miss q .b)+fold L (fun q=>miss q .c)))≤fold L (area S):=by
 induction L with
 | nil=>dsimp [fold];grind
 | cons q L ih=>
  have w:=wp q (by simp);have y:=ok q (by simp)
  have a:=each S k q .a w y;have b:=each S k q .b w y;have c:=each S k q .c w y
  have tail:=ih (fun t h=>wp t (by simp [h])) (fun t h=>ok t (by simp [h]))
  dsimp only [fold,area] at tail ⊢;grind
theorem divided (q:Row R)(p:Port)(wp:0≤q.weight):0≤q.weight-miss q p:=by
 dsimp [miss];split <;> grind
theorem oneNeeded (q:Row R)(wp:0≤q.weight):
 q.weight-erased q≤(q.weight-miss q .a)+(q.weight-miss q .b)+(q.weight-miss q .c):=by
 dsimp [erased,miss]
 by_cases a:q.spin .a=0 <;> by_cases b:q.spin .b=0 <;> by_cases c:q.spin .c=0 <;> simp [a,b,c] <;> grind
theorem oneLower (S:PositiveSpectrum R)(k:Nat)(L:List (Row R))(wp:∀q∈L,0≤q.weight)(ok:∀q∈L,grade k q):
 S.a k*(fold L Row.weight-fold L erased)≤fold L (area S):=by
 induction L with
 | nil=>dsimp [fold];grind
 | cons q L ih=>
  have w:=wp q (by simp);have y:=ok q (by simp)
  have a:=each S k q .a w y;have b:=each S k q .b w y;have c:=each S k q .c w y
  have n:=oneNeeded q w
  have d:=OrderedRing.mul_nonneg (S.nn k) (show 0≤(q.weight-miss q .a)+(q.weight-miss q .b)+(q.weight-miss q .c)-(q.weight-erased q) by grind)
  have tail:=ih (fun t h=>wp t (by simp [h])) (fun t h=>ok t (by simp [h]))
  dsimp only [fold,area] at tail ⊢;grind
theorem unrestricted (q:Row R):grade 1 q:=by intro p;by_cases z:q.spin p=0 <;> omega
theorem centre_blind (q:Row R)(even:∀p,∃n,q.spin p=2*n):grade 2 q:=by
 intro p;obtain ⟨n,h⟩:=even p;omega
theorem first_costs (S:PositiveSpectrum R):4*S.a 1*S.a 1=3 ∧ S.a 2*S.a 2=2:=by
 have u:=S.eigen 1;have v:=S.eigen 2;dsimp [num] at u v;grind
#print axioms lower
#print axioms oneLower
#print axioms first_costs
end LQG.Kinematics.PetalOrientation.WilsonReference.Copy.AllSpin
