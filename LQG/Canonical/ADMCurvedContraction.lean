import Std
/-! Local tensor algebra in arbitrary (non-Riemann-normal) coordinates:
contraction of the actual 3-dimensional ADM inverse-DeWitt metric
direction with the principal Ricci/lapse variation. Both tracefree
momentum and genuinely nondiagonal spatial metric/inverse are allowed.
Only the inverse-metric and nonvanishing volume relations are used.
No equation of motion or vanishing connection is assumed. -/
namespace LQG.Canonical.CurvedADM
open Lean.Grind Std
inductive Ix | x | y | z deriving DecidableEq
abbrev Mat (R:Type):=Ix→Ix→R
variable {R:Type} [CommRing R]
def three (f:Ix→R):R:=f .x+f .y+f .z
def prod (A B:Mat R):Mat R:=fun i j=>three fun k=>A i k*B k j
def Id : Mat R:=fun i j=>if i=j then 1 else 0
def sm (a:R)(A:Mat R):Mat R:=fun i j=>a*A i j
def sub (A B:Mat R):Mat R:=fun i j=>A i j-B i j
def tr (A:Mat R):R:=three fun i=>A i i
theorem assoc (A B C:Mat R):prod (prod A B) C=prod A (prod B C):=by
  funext i j;unfold prod three;grind
theorem left_id (A:Mat R):prod Id A=A:=by
  funext i j;cases i <;>simp [Id,prod,three] <;>grind
theorem right_id (A:Mat R):prod A Id=A:=by
  funext i j;cases j <;>simp [Id,prod,three] <;>grind
theorem tr_id:tr (Id:Mat R)=3:=by simp [tr,Id,three];grind
theorem cyclic (A B:Mat R):tr (prod A B)=tr (prod B A):=by unfold tr prod three;grind
theorem tr_sub (A B:Mat R):tr (sub A B)=tr A-tr B:=by unfold tr sub three;grind
theorem tr_sm (a:R)(A:Mat R):tr (sm a A)=a*tr A:=by unfold tr sm three;grind
theorem sub_left (A B C:Mat R):prod (sub A B) C=sub (prod A C) (prod B C):=by
  funext i j;unfold prod sub three;grind
theorem sub_right (A B C:Mat R):prod A (sub B C)=sub (prod A B) (prod A C):=by
  funext i j;unfold prod sub three;grind
theorem sm_left (a:R)(A B:Mat R):prod (sm a A) B=sm a (prod A B):=by
  funext i j;unfold prod sm three;grind
theorem sm_right (a:R)(A B:Mat R):prod A (sm a B)=sm a (prod A B):=by
  funext i j;unfold prod sm three;grind

/-- Raise/lower using q and its true inverse u; P is the contravariant
weight-1 momentum density; H is the *covariant* Hessian of a lapse. -/
def deWitt (q P:Mat R):Mat R:=
  sub (sm 2 (prod q (prod P q))) (sm (tr (prod P q)) q)
def ricciSymbol (u H:Mat R):Mat R:=
  sub (sm (tr (prod u H)) u) (prod (prod u H) u)

theorem mixed_trace (P H:Mat R):
    tr (prod (sub (sm 2 P) (sm (tr P) Id)) (sub (sm (tr H) Id) H))=
      -2*tr (prod P H) := by
  simp only [sub_left,sub_right,sm_left,sm_right,tr_sub,tr_sm,left_id,right_id,tr_id]
  grind

theorem deWitt_as_mixed (q P:Mat R):
    deWitt q P=prod q (sub (sm 2 (prod P q)) (sm (tr (prod P q)) Id)) := by
  simp only [deWitt,sub_right,sm_right,right_id]
theorem ricci_as_mixed (u H:Mat R):
    ricciSymbol u H=prod (sub (sm (tr (prod u H)) Id) (prod u H)) u := by
  simp only [ricciSymbol,sub_left,sm_left,left_id]

theorem curved_contraction (q u P H:Mat R) (left:prod u q=Id) (right:prod q u=Id) :
    tr (prod (deWitt q P) (ricciSymbol u H))= -2*tr (prod P H) := by
  let A:=sub (sm 2 (prod P q)) (sm (tr (prod P q)) Id)
  let B:=sub (sm (tr (prod u H)) Id) (prod u H)
  rw [deWitt_as_mixed,ricci_as_mixed]
  change tr (prod (prod q A) (prod B u))=_
  calc
    _ = tr (prod (prod B u) (prod q A)) := cyclic _ _
    _ = tr (prod B (prod (prod u q) A)) := by rw [assoc B u,assoc u q]
    _ = tr (prod A B) := by rw [left,left_id,cyclic]
    _ = -2*tr (prod (prod P q) (prod u H)) := mixed_trace _ _
    _ = _ := by rw [assoc P q,←assoc q u,right,left_id]

/-- The √det and its inverse cancel under contraction. The other metric
and kinetic gradient terms multiply the lapse itself; they cancel only
after antisymmetrizing in the two smearings, not termwise. -/
def densityPair (vol inv:R)(q u P H:Mat R) : R:=
  tr (prod (sm inv (deWitt q P)) (sm vol (ricciSymbol u H)))
theorem volume_contract (vol inv:R)(unit:inv*vol=1)(q u P H:Mat R)
    (left:prod u q=Id) (right:prod q u=Id):
    densityPair vol inv q u P H= -2*tr (prod P H):=by
  unfold densityPair
  rw [sm_left,sm_right,tr_sm,tr_sm,←Semiring.mul_assoc,unit,Semiring.one_mul,curved_contraction q u P H left right]
theorem antisym_principal (vol inv n m localPart:R)(unit:inv*vol=1)(q u P HN HM:Mat R)
    (left:prod u q=Id) (right:prod q u=Id):
    m*(n*localPart+densityPair vol inv q u P HN)-n*(m*localPart+densityPair vol inv q u P HM)=
      2*(n*tr (prod P HM)-m*tr (prod P HN)):=by
  simp only [volume_contract vol inv unit q u P _ left right];grind
#print axioms curved_contraction
#print axioms antisym_principal
end LQG.Canonical.CurvedADM
