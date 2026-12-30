import LQG.Canonical.ChangingSpinCavityPhysical
/-! Exact nonlinear resolvent difference between two depth cutoffs,
obtained before any majorization. Applicable to the original signed
hop amplitudes because the edge factors enter as their squares. -/
namespace LQG.Canonical.ConeHP
open Lean.Grind Std
variable {K R S:Type} [Field R] [CommRing K]
def selfEnergy (next:S→Bool→S) (w:S→Bool→K) (A:Nat→S→K) : Nat→S→K
  | 0,_=>0
  | n+1,s=>w s true*A n (next s true)+w s false*A n (next s false)
abbrev scalar (L:Lift R K) (next:S→Bool→S) (shift:S→R) (w:S→Bool→R) (r:R) : Nat→S→K :=
  fun n s=>value L (green next shift w r n s)
abbrev kw (L:Lift R K) (w:S→Bool→R) (s:S) (b:Bool):K:=L.f (w s b)
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem schur_unit (L:Lift R K) (next:S→Bool→S) (shift:S→R) (w:S→Bool→R) (r:R)
    (hr:0<r) (hw:∀s b,0≤w s b) (m:Nat) (s:S):
    (upper L (shift s) r-selfEnergy next (kw L w) (scalar L next shift w r) m s)*
      scalar L next shift w r m s=1 := by
  cases m with
  | zero=>
    change (_-0)*_=1
    have h:=upper_inverse L (shift s) r hr
    change (upper L (shift s) r-0)*value L (invert (shift s) r)=1;grind
  | succ m=>
    let A:=green next shift w r m (next s true)
    let B:=green next shift w r m (next s false)
    let X:=Xpart (shift s) (w s true) (w s false) A B
    let Y:=Ypart r (w s true) (w s false) A B
    have u:=OrderedRing.mul_nonneg (hw s true) (Preorder.le_of_lt (loss_positive next shift w r hr hw m (next s true)))
    have v:=OrderedRing.mul_nonneg (hw s false) (Preorder.le_of_lt (loss_positive next shift w r hr hw m (next s false)))
    have h:0<Y:=by dsimp only [Y,Ypart,A,B];grind
    have e:=upper_inverse L X Y h
    have rel:upper L X Y = upper L (shift s) r-(L.f (w s true)*value L A+
      L.f (w s false)*value L B):=by
        dsimp only [X,Y,Xpart,Ypart,upper,value]
        simp only [L.add,L.sub,L.mul];grind
    rw [rel] at e;exact e

theorem difference (L:Lift R K) (next:S→Bool→S) (shift:S→R) (w:S→Bool→R) (r:R)
    (hr:0<r) (hw:∀s b,0≤w s b) (m k:Nat) (s:S):
    let A:=scalar L next shift w r
    let E:=selfEnergy next (kw L w) A
    A m s-A k s=(A m s*A k s)*(E m s-E k s) := by
  let A:=scalar L next shift w r
  let E:=selfEnergy next (kw L w) A
  let z:=upper L (shift s) r
  have u:(z-E m s)*A m s=1:=schur_unit L next shift w r hr hw m s
  have v:(z-E k s)*A k s=1:=schur_unit L next shift w r hr hw k s
  change A m s-A k s=(A m s*A k s)*(E m s-E k s)
  calc
    _ = A m s*((z-E k s)*A k s)-A k s*((z-E m s)*A m s) := by rw [u,v,Semiring.mul_one,Semiring.mul_one]
    _ = _ := by grind
#print axioms difference
end LQG.Canonical.ConeHP
