import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic
/-! Finite Hecke-type incidence counts in Gauss/spatial rigging.
We count the genuine translated target labels from a fixed source,
not postulated valences of an abstract matrix. The two finite
component subgroups below are the conjugate images of π₀ of the
intersection, with their actual group equivalence. -/
noncomputable section
namespace LQG.Kinematics.KS.CompactIncidence
open MulAction
variable {G X:Type*} [Group G] [MulAction G X]
def arity (x y:X):ℕ:=Nat.card (orbit (stabilizer G x) y)
theorem littleIntersection (x y:X):stabilizer (stabilizer G x) y=
 (stabilizer G y).subgroupOf (stabilizer G x):=by
 ext k
 rfl
theorem arity_is_index (x y:X):
 arity (G:=G) x y=(stabilizer G y).relIndex (stabilizer G x):=by
 change Nat.card (orbit (stabilizer G x) y)=Nat.card
   ((stabilizer G x) ⧸ (stabilizer G y).subgroupOf (stabilizer G x))
 rw [← littleIntersection]
 exact Nat.card_congr (orbitEquivQuotientStabilizer _ _)
variable {A B:Type*}[Group A][Group B]
theorem weightBalance (Lx:Subgroup A)(Ly:Subgroup B)(common:Lx≃*Ly):
 Lx.index*Nat.card B=Ly.index*Nat.card A:=by
 have cardEq:Nat.card Lx=Nat.card Ly:=Nat.card_congr common.toEquiv
 calc
  _=Lx.index*(Ly.index*Nat.card Ly):=by rw [Ly.index_mul_card]
  _=Ly.index*(Lx.index*Nat.card Lx):=by rw [cardEq]; ac_rfl
  _=_:=by rw [Lx.index_mul_card]
/-- Each projected bounded magnetic matrix coefficient z can be
summed on either genuine finite coset fibre. -/
theorem transportedCoefficient (Lx:Subgroup A)(Ly:Subgroup B)(common:Lx≃*Ly)
 [Fintype (A ⧸ Lx)] [Fintype (B ⧸ Ly)] (z:ℂ):
 (∑ _ : A ⧸ Lx,(Nat.card B:ℂ)*z)=(∑ _ : B ⧸ Ly,(Nat.card A:ℂ)*z):=by
 have h:=weightBalance Lx Ly common
 have cx:Fintype.card (A ⧸ Lx)=Lx.index:=by rw [Lx.index_eq_card,Nat.card_eq_fintype_card]
 have cy:Fintype.card (B ⧸ Ly)=Ly.index:=by rw [Ly.index_eq_card,Nat.card_eq_fintype_card]
 simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,cx,cy]
 have cast:((Lx.index:ℂ)*(Nat.card B:ℂ))=((Ly.index:ℂ)*(Nat.card A:ℂ)):=by exact_mod_cast h
 simpa only [mul_assoc] using congrArg (fun t:ℂ=>t*z) cast
end LQG.Kinematics.KS.CompactIncidence
