import LQG.Geometry.EqualSpinShapeSelectors
/-! Complete geometric operator algebra for a four-face equal-spin node.
A selected volume hop between neighboring pair-spin eigenspaces is
nonzero at every internal bond. Concatenating them constructs each
matrix unit, rather than invoking irreducibility or a density theorem. -/
namespace LQG.Geometry.EqualSpinMatrixUnits
open Lean.Grind LQG.Geometry.EqualSpinShapeSelectors LQG.Geometry.JacobiShapeMetric
open LQG.Geometry.FourFaceFourthReturns LQG.Geometry.FourFaceVolumeTrace
open LQG.Geometry.EqualSpinVolumeChain
set_option maxHeartbeats 1800000

def unit (n i j:Nat) (w:Word) := ∀f:Nat→Rat,∀r,r≤n→act n w f r=if r=i then f j else 0
theorem diag (n k:Nat) : unit n k k (select n k) := fun f r h=>selected n k r f h

def move (n i:Nat) (a:Rat) (w:Word) := Word.sc a⁻¹ (.comp (select n i) (.comp .volume w))
theorem moveAt (n i:Nat) (a:Rat) (w:Word) (f:Nat→Rat) (r:Nat) (hr:r≤n) :
 act n (move n i a w) f r=a⁻¹*(if r=i then step n (act n w f) i else 0) := by
 unfold move;simp only [act,selected n i r _ hr]

theorem unonzero (n r:Nat) (hr:r<n) : u n r≠0 ∧ v n r≠0 := by
 have p:=no_gap n (r+1) (by omega) (by omega)
 have x:wt r*u n r=W n (r+1):=divide _ _ (wtNz r)
 have y:wt (r+1)*v n r=W n (r+1):=divide _ _ (wtNz _)
 constructor <;> intro z <;> grind

theorem up (n r j:Nat) (hr:r<n) (w:Word) (hw:unit n r j w) :
 unit n (r+1) j (move n (r+1) (v n r) w) := by
 intro f s hs;rw [moveAt _ _ _ _ _ _ hs]
 by_cases h:s=r+1
 · rw [ite_eq_left h,ite_eq_left h]
   have orig:=hw f r (by omega);rw [ite_eq_left rfl] at orig
   have kill:u n (r+1)*act n w f (r+2)=0 := by
     by_cases hd:r+2≤n
     · rw [hw f (r+2) hd,ite_eq_right (by omega : r+2≠r)];grind
     · have e:r+1=n:=by omega
       rw [e];unfold u;rw [(end_weights n).2,Field.div_eq_mul_inv];grind
   have t:=Field.mul_inv_cancel (unonzero n r hr).2
   simp only [step,orig,kill];grind
 · rw [ite_eq_right h,ite_eq_right h];grind

theorem down (n r j:Nat) (hr:r<n) (w:Word) (hw:unit n (r+1) j w) :
 unit n r j (move n r (u n r) w) := by
 intro f s hs;rw [moveAt _ _ _ _ _ _ hs]
 by_cases h:s=r
 · rw [ite_eq_left h,ite_eq_left h]
   have orig:=hw f (r+1) (by omega);rw [ite_eq_left rfl] at orig
   have t:=Field.mul_inv_cancel (unonzero n r hr).1
   cases r with
   | zero=>simp only [step,orig];grind
   | succ r=>have kill:=hw f r (by omega)
             rw [ite_eq_right (by omega : r≠r+1+1)] at kill
             simp only [step,orig,kill];grind
 · rw [ite_eq_right h,ite_eq_right h];grind

theorem compose (n i j l:Nat) (hj:j≤n) (w v:Word) (hw:unit n i j w) (hv:unit n j l v) :
 unit n i l (.comp w v) := by
 intro f k hk;simp [act,hw _ _ hk,hv f j hj]

def toZ (n:Nat) : Nat→Word
 | 0=>select n 0
 | r+1=>.comp (toZ n r) (move n r (u n r) (select n (r+1)))
def fromZ (n:Nat) : Nat→Word
 | 0=>select n 0 | r+1=>move n (r+1) (v n r) (fromZ n r)
theorem toZ_ok (n j:Nat) (hj:j≤n) : unit n 0 j (toZ n j) := by
 induction j with
 | zero=>exact diag _ _
 | succ j ih=>exact compose _ _ _ _ (by omega) _ _ (ih (by omega)) (down _ _ _ (by omega) _ (diag _ _))
theorem fromZ_ok (n i:Nat) (hi:i≤n) : unit n i 0 (fromZ n i) := by
 induction i with
 | zero=>exact diag _ _
 | succ i ih=>exact up _ _ _ (by omega) _ (ih (by omega))
def polyUnit (n i j:Nat) := Word.comp (fromZ n i) (toZ n j)
theorem complete_units (n i j:Nat) (hi:i≤n) (hj:j≤n) : unit n i j (polyUnit n i j) :=
 compose n i 0 j (by omega) _ _ (fromZ_ok n i hi) (toZ_ok n j hj)
#print axioms complete_units
end LQG.Geometry.EqualSpinMatrixUnits
