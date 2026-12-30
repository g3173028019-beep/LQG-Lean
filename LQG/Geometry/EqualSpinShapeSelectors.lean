import LQG.Geometry.FourFaceFourthReturns
/-! Exact projective readout of any intermediate spin from a polynomial
in a single physical pair grasp, with no spectral table or unproved
dimension assumption. Words below are genuine ordered geometric operators. -/
namespace LQG.Geometry.EqualSpinShapeSelectors
open Lean.Grind LQG.Geometry.EqualSpinVolumeColumns LQG.Geometry.JacobiShapeMetric
open LQG.Geometry.FourFaceFourthReturns LQG.Geometry.FourFaceVolumeTrace
set_option maxHeartbeats 1700000

inductive Word where
 | one | pair | volume | sc (a:Rat) (w:Word) | add (w v:Word) | comp (w v:Word)
def act (n:Nat) : Word→(Nat→Rat)→(Nat→Rat)
 | .one,f=>f | .pair,f=>fun k=>eig n k*f k | .volume,f=>step n f
 | .sc a w,f=>fun k=>a*act n w f k
 | .add w v,f=>fun k=>act n w f k+act n v f k
 | .comp w v,f=>act n w (act n v f)

def filter (n k l:Nat) : Word :=
 .sc (eig n (k:Rat)-eig n (l:Rat))⁻¹ (.add .pair (.sc (-(eig n (l:Rat))) .one))
theorem filter_on (n k l r:Nat) (f:Nat→Rat) : act n (filter n k l) f r=
 (eig n (k:Rat)-eig n (l:Rat))⁻¹*((eig n (r:Rat)-eig n (l:Rat))*f r) := by
 unfold filter;simp only [act];grind

theorem nz (n k l:Nat) (h:k≠l) : eig n (k:Rat)-eig n (l:Rat)≠0 := by
 by_cases hk:k<l
 · have p:=eig_separated n k l hk;grind
 · have p:=eig_separated n l k (by omega);grind
theorem filter_keep (n k l:Nat) (h:k≠l) (f:Nat→Rat) : act n (filter n k l) f k=f k := by
 rw [filter_on];have t:=Field.mul_inv_cancel (nz n k l h);grind
theorem filter_erase (n k l:Nat) (f:Nat→Rat) : act n (filter n k l) f l=0 := by rw [filter_on];grind

/-- Product of all normalized spectral factors below m, except the kept label k. -/
def sieve (n k:Nat) : Nat→Word
 | 0=>.one | m+1=>if m=k then sieve n k m else .comp (filter n k m) (sieve n k m)
theorem keeps (n k m:Nat) (f:Nat→Rat):act n (sieve n k m) f k=f k := by
 induction m with
 | zero=>rfl
 | succ m ih=>
   by_cases h:m=k
   · simpa only [sieve,ite_eq_left h] using ih
   · rw [sieve,ite_eq_right h,act,filter_keep _ _ _ (by omega),ih]
theorem erases (n k m i:Nat) (hi:i<m) (hne:i≠k) (f:Nat→Rat):
 act n (sieve n k m) f i=0 := by
 induction m with
 | zero=>omega
 | succ m ih=>
   by_cases h:m=k
   · rw [sieve,ite_eq_left h,ih (by omega)]
   · rw [sieve,ite_eq_right h,act];by_cases e:i=m
     · subst i;exact filter_erase _ _ _ _
     · rw [filter_on,ih (by omega)];grind

def select (n k:Nat) := sieve n k (n+1)
theorem selected (n k i:Nat) (f:Nat→Rat) (hi:i≤n) :
 act n (select n k) f i=if i=k then f k else 0 := by
 by_cases h:i=k
 · subst i;rw [ite_eq_left rfl];exact keeps n k _ f
 · rw [ite_eq_right h];exact erases _ _ _ _ (by omega) h f
#print axioms selected
end LQG.Geometry.EqualSpinShapeSelectors
