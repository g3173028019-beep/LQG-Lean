import LQG.Geometry.EqualSpinPhysicalNullity
/-! Genuine normalized second moment of the signed grasp in the completely
mixed four-equal-spin singlet. Take the trace of two *successive* sparse
matrix actions: this includes both traversals of every adjacent link and
the true zero boundary couplings. Overall 1/16 converts K² to Q². -/
namespace LQG.Geometry.FourFaceVolumeTrace
open Lean.Grind LQG.Geometry.EqualSpinVolumeColumns LQG.Geometry.EqualSpinVolumeParity
open LQG.Geometry.LegendreSchwingerChart LQG.Geometry.FourFaceFiniteTransform
set_option maxHeartbeats 1600000
def wt (k:Nat) : Rat := 2*(k:Rat)+1
def normalized (n:Nat) (w:Nat→Rat) (k:Nat) := row n w k/wt k
def basis (r k:Nat) : Rat := if k=r then 1 else 0
def trDiag (n k:Nat) := -normalized n (normalized n (basis k)) k
def paired (n k:Nat) := rise n k*fall n ((k+1:Nat):Rat)/(wt k*wt (k+1))
def link (n:Nat) : Nat→Rat | 0=>0 | k+1=>paired n k

theorem wtPos (k:Nat) : 0<wt k := by
 have e:=OrderedRing.natCast_nonneg (R:=Rat) (a:=k);unfold wt;grind
theorem divide (x y:Rat) (ne:y≠0) : y*(x/y)=x := by
 have e:=Field.mul_inv_cancel ne;rw [Field.div_eq_mul_inv];grind
theorem wtNz (k:Nat) : wt k≠0:=by have e:=wtPos k;grind
theorem productNz (x y:Rat) (px:0<x) (py:0<y) : x*y≠0 := by have e:=OrderedRing.mul_pos px py;grind

theorem normalized_row (n:Nat) (w:Nat→Rat) (k:Nat) : wt k*normalized n w k=row n w k :=
 divide _ _ (wtNz k)
theorem pair_rule (n k:Nat) : wt k*wt (k+1)*paired n k=rise n k*fall n ((k+1:Nat):Rat) :=
 divide _ _ (productNz _ _ (wtPos k) (wtPos _))

theorem offdiagonal (n k:Nat) :
    wt (k+1)*normalized n (basis k) (k+1)=rise n k ∧
    wt k*normalized n (basis (k+1)) k= -fall n ((k+1:Nat):Rat) := by
 constructor
 · rw [normalized_row];simp only [row,basis,if_pos rfl,show k+2≠k by omega,if_false];grind
 · rw [normalized_row]
   cases k with
   | zero=>simp [row,basis]
   | succ k=>simp only [row,basis,if_pos rfl,show k≠k+2 by omega,if_false];grind

theorem productRead (n k:Nat) :
    normalized n (basis k) (k+1)*normalized n (basis (k+1)) k= -paired n k := by
 obtain ⟨e,f⟩:=offdiagonal n k
 apply cancel _ _ _ (productNz _ _ (wtPos k) (wtPos (k+1)))
 calc _ = (wt (k+1)*normalized n (basis k) (k+1))*(wt k*normalized n (basis (k+1)) k) := by grind
      _ = _ := by rw [e,f];have h:=pair_rule n k;grind

theorem diagonal_links (n k:Nat) : trDiag n k=link n k+link n (k+1) := by
 have h:=normalized_row n (normalized n (basis k)) k
 cases k with
 | zero=>
   have p:=productRead n 0
   have e:normalized n (basis 1) 0= -fall n 1:=by have f:=(offdiagonal n 0).2;change (2*(0:Rat)+1)*_= _ at f;grind
   rw [e] at p
   change wt 0*normalized n (normalized n (basis 0)) 0= -fall n 1*normalized n (basis 0) 1 at h
   change (2*(0:Rat)+1)*_= _ at h
   change -normalized n (normalized n (basis 0)) 0=0+paired n 0;grind
 | succ k=>
   have ha:=(offdiagonal n k).1
   have hb:=(offdiagonal n (k+1)).2
   have pa:=productRead n k;have pb:=productRead n (k+1)
   change wt (k+1)*normalized n (normalized n (basis (k+1))) (k+1)=
     rise n k*normalized n (basis (k+1)) k-fall n ((k+2:Nat):Rat)*normalized n (basis (k+1)) (k+2) at h
   change -normalized n (normalized n (basis (k+1))) (k+1)=paired n k+paired n (k+1)
   apply cancel _ _ _ (wtNz (k+1))
   have dsee: fall n ((k+2:Nat):Rat)= -(wt (k+1)*normalized n (basis (k+2)) (k+1)) := by grind
   calc _ =
       -(rise n k*normalized n (basis (k+1)) k-fall n ((k+2:Nat):Rat)*normalized n (basis (k+1)) (k+2)) := by grind
      _ = wt (k+1)*(-(normalized n (basis k) (k+1)*normalized n (basis (k+1)) k)-
         normalized n (basis (k+1)) (k+2)*normalized n (basis (k+2)) (k+1)) := by rw [←ha,dsee];grind
      _ = _ := by rw [pa,pb];grind

theorem last_link (n:Nat) : link n (n+1)=0 := by
 change rise n n*fall n ((n+1:Nat):Rat)/(wt n*wt (n+1))=0
 rw [(irreducible n n).2.2.1];grind [Field.div_eq_mul_inv]

theorem trace_fold (n:Nat) : sums (n+1) (trDiag n)=2*sums (n+1) (link n) := by
 rw [show trDiag n=(fun k=>link n k+link n (k+1)) from funext (diagonal_links n),sum_add]
 have eq:=sum_shift (n+1) (link n);rw [last_link] at eq;change sums _ _+0=_ at eq;grind

/-- No eigenbasis normalization enters the trace; v=−iK/4 is dimensionless. -/
def meanQ2 (n:Nat) := sums (n+1) (trDiag n)/(16*((n:Rat)+1))
#print axioms trace_fold
end LQG.Geometry.FourFaceVolumeTrace
