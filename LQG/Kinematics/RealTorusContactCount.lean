import LQG.Kinematics.ProperTorusNetwork
import LQG.Kinematics.TorusKnotRealFlux
import Mathlib.RingTheory.RootsOfUnity.Complex
/-! For two nonparallel primitive curves on the SAME real spatial Clifford
torus, the number of actual common vertices is |ps-qr|. This independent
enumeration uses genuine complex roots of unity, not a sampled mesh.
Combined with the free cycle dictionary, the rank is |ps-qr|+1. -/
noncomputable section
namespace LQG.Kinematics.Graph.TorusCount
open Trefoil Trefoil.TorusKnot Trefoil.TorusKnot.Intersection ClosedCarrier
open ClosedCarrier.Gluing.CommonCycles
private def c (t:Phase ℝ):ℂ:=⟨t.val.re,t.val.im⟩
private theorem norm_c (t:Phase ℝ):Complex.normSq (c t)=1:=by
  simpa only [c,Complex.normSq_apply,Z.norm] using t.property
private def unit (t:Phase ℝ):ℂˣ:=Units.mk0 (c t) (fun e=>by have q:=norm_c t;rw [e] at q;norm_num at q)
private theorem unit_inj:Function.Injective unit:=by
  intro u v e;have q:=congrArg (fun x:ℂˣ=>(x:ℂ)) e
  exact Subtype.ext (Z.ext (congrArg Complex.re q) (congrArg Complex.im q))
private theorem one_unit:unit 1=1:=Units.ext rfl
private theorem mul_unit (s t:Phase ℝ):unit (s*t)=unit s*unit t:=by
  ext <;> rfl
private theorem inv_unit (s:Phase ℝ):unit s⁻¹=(unit s)⁻¹:=by
  have e:=congrArg unit (ClosedCarrier.Laws.inverseL s)
  rw [mul_unit,one_unit] at e
  exact eq_inv_of_mul_eq_one_left e
private theorem unit_pow (s:Phase ℝ) (n:ℕ):unit (natPower s n)=unit s^n:=by
  induction n with
  | zero=>simpa only [pow_zero] using one_unit
  | succ n ih=>change unit (s*natPower s n)=_;rw [mul_unit,ih,pow_succ']
private theorem unit_deck (s:Phase ℝ) (z:ℤ):unit (deckPower s z)=unit s^z:=by
  cases z with
  | ofNat n=>simpa using unit_pow s n
  | negSucc n=>change unit (natPower s (n+1))⁻¹=_;rw [inv_unit,unit_pow,zpow_negSucc]
private theorem unsigned (g:ℂˣ) (d:ℤ):g^d=1 ↔ g^d.natAbs=1:=by
  cases d with
  | ofNat n=>simp
  | negSucc n=>simp [zpow_negSucc]
private theorem root_test (s:Phase ℝ) (z:ℤ):deckPower s z=1 ↔ unit s∈rootsOfUnity z.natAbs ℂ:=by
  rw [_root_.mem_rootsOfUnity];change _ ↔ unit s^z.natAbs=1
  rw [←unsigned,←unit_deck,←one_unit];exact unit_inj.eq_iff.symm
private def fromRoot {n:ℕ} (hn:n≠0) (x:rootsOfUnity n ℂ):Phase ℝ:=by
  let y:ℂ:=(x.val:ℂ)
  have e:x.val^n=1:=(_root_.mem_rootsOfUnity ..).mp x.property
  have pow:y^n=1:=by simpa [y] using congrArg (fun u:ℂˣ=>(u:ℂ)) e
  have norm:‖y‖=1:=Complex.norm_eq_one_of_pow_eq_one pow hn
  refine ⟨⟨y.re,y.im⟩,?_⟩
  change y.re*y.re+y.im*y.im=1
  rw [←Complex.normSq_apply,←Complex.sq_norm,norm];norm_num
private theorem returns {n:ℕ} (hn:n≠0) (x:rootsOfUnity n ℂ):unit (fromRoot hn x)=x.val:=Units.ext (Complex.ext rfl rfl)
def rootEquiv (a b:Slope) (ne:det a b≠0):Roots (R:=ℝ) a b ≃ rootsOfUnity (det a b).natAbs ℂ where
  toFun t:=⟨unit t.val,(root_test t.val _).mp t.property⟩
  invFun x:=by
    have n:(det a b).natAbs≠0:=Int.natAbs_ne_zero.mpr ne
    exact ⟨fromRoot n x,(root_test _ _).mpr ((returns n x).symm ▸ x.property)⟩
  left_inv t:=Subtype.ext (unit_inj (returns _ _))
  right_inv x:=Subtype.ext (returns _ _)
def physicalEquiv {l r:ℝ} (h:Radii l r) (a b:Slope):Roots (R:=ℝ) a b ≃ Hit (curves l r a b) where
  toFun:=touch h a b
  invFun:=cutPhase h a b
  left_inv:=point_read h a b
  right_inv:=phase_read h a b
theorem physical_card {l r:ℝ} (h:Radii l r) (a b:Slope) (ne:det a b≠0):
    Nat.card (Hit (curves l r a b))=(det a b).natAbs:=by
  haveI:NeZero (det a b).natAbs:=⟨Int.natAbs_ne_zero.mpr ne⟩
  exact (Nat.card_congr ((physicalEquiv h a b).symm.trans (rootEquiv a b ne))).trans (Complex.card_rootsOfUnity _)
#print axioms physical_card
end LQG.Kinematics.Graph.TorusCount
