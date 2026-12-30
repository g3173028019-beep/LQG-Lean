import LQG.Canonical.ChangingSpinBornLoss
import LQG.Canonical.ChangingSpinProjectionGap
/-! Projection tests in the original parameter convention of
Zhang--Lewandowski--Ma, kappa_1=2, g=(1+beta²) pi/alpha. The
field parameter 'pi' is the positive numerical normalization (the
usual real pi on specialization); no property of pi beyond positivity
is used. Division-free inequalities on alpha avoid ambiguous inverse
order conventions. -/
namespace LQG.Canonical.AlphaProjection
open Lean.Grind Std ConeHP ConePencil SpinForm PositiveEnvelope RiccatiTrial
variable {R:Type}[Field R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
attribute [local instance] Semiring.natCast
def factor(pi β:R):R:=(1+β^2)*pi
def coupling(pi β α:R):R:=factor pi β*α⁻¹
private theorem rat_id (J:RatLift R)(m n:Nat)(q:Rat)(hq:q*(n:Rat)=(m:Rat)):
    J.f q*(n:R)=(m:R):=by
  have eq:=congrArg J.f hq;rw [J.times,J_nat,J_nat] at eq;exact eq
theorem align (J:RatLift R)(pi β α:R)(ap:0<α):
    (2≤coupling pi β α ↔ 2*α≤factor pi β) ∧
    (coupling pi β α≤J.f gRat ↔ 100*factor pi β≤203*α) ∧
    (J.f gHi≤coupling pi β α ↔ 41*α≤20*factor pi β):=by
  let A:=factor pi β;let g:=coupling pi β α
  have m:=Field.inv_mul_cancel (Preorder.ne_of_gt ap)
  have eq:g*α=A:=by have t:=congrArg (fun z:R=>A*z) m;dsimp only [g,coupling,A] at *;grind
  have rat1:=rat_id J 203 100 gRat (by decide +kernel)
  have rat2:=rat_id J 41 20 gHi (by decide +kernel)
  simp only [← Semiring.ofNat_eq_natCast] at rat1 rat2
  have r1:=congrArg (fun x:R=>x*α) rat1;have r2:=congrArg (fun x:R=>x*α) rat2
  change (2≤g↔_) ∧ (g≤J.f gRat↔_) ∧ (J.f gHi≤g↔_)
  have l(x y:R):x≤y↔x*α≤y*α:=by
    constructor
    · intro h;exact OrderedRing.mul_le_mul_of_nonneg_right h (Preorder.le_of_lt ap)
    · intro h;apply Classical.byContradiction;intro no
      have b:=OrderedRing.mul_lt_mul_of_pos_right (show y<x by grind) ap;grind
  rw [l 2 g,l g (J.f gRat),l (J.f gHi) g,eq]
  change (2*α≤A↔2*α≤A) ∧ (A≤J.f gRat*α↔100*A≤203*α) ∧ (J.f gHi*α≤A↔41*α≤20*A)
  constructor
  · exact Iff.rfl
  constructor <;>constructor <;>intro h <;>grind

theorem alpha_gap{J:RatLift R}(Q:Roots J)(pi β α:R)(ap:0<α)(small:41*α≤20*factor pi β)(n t:Nat)(f:V n→R×R):
    (coupling pi β α-J.f gHi)*onSite Q 0*normC n f≤
      (expectationC nextT (onSite Q) (signed Q) (coupling pi β α) n t f).1:=
  complex_gap Q _ ((align J pi β α ap).2.2.mpr small) n t f
theorem alpha_loss{J:RatLift R}(Q:Roots J)(pi β α:R)(ap:0<α)(w:2*α≤factor pi β)(lo:100*factor pi β≤203*α)
    (N:Nat)(c:Fin N→R)(L:List (R×R))(truth:∀a∈L,0≤a.2 ∧ finiteLevel Q (coupling pi β α) (28+N) a.1)
    (normid:lsum Prod.snd L=mass nextT (28+N) 0 (negFrame Q N c))
    (energyid:lsum (fun a=>a.1*a.2) L=eng Q (coupling pi β α) (28+N) 0 (negFrame Q N c)):
    3*lsum Prod.snd L≤10000*lsum discarded L:=by
  have x:=align J pi β α ap
  exact negative_weight Q _ (x.1.mpr w) (x.2.1.mpr lo) N c L truth normid energyid
#print axioms alpha_gap
#print axioms alpha_loss
end LQG.Canonical.AlphaProjection
