import LQG.Canonical.ChildCurvatureSigns
import LQG.Canonical.SymmetricVertexWitness
/-! A variational obstruction on the true reached child, already when
the old four-valent diagonal is positive. It is not necessary to infer
a sign from the parent Rayleigh value or to assume a diagonal spectrum
for the full graph-changing constraint. -/
namespace LQG.Canonical.ChildOpen
noncomputable section
open Matrix Finset LQG.Canonical.HalfArray LQG.Geometry.ALFinite
open LQG.Geometry.HalfSpinActual (B)
open LQG.Canonical.SpecialLoop (witness valid_witness)
open scoped ComplexOrder
def onlyChild (κ:ℝ) (k:Fin 3) (w:B→ℂ):B⊕Rows→ℂ:=Sum.elim 0 (child κ k w)
theorem child_rayleigh (β κ₁ κ₄ κ₆ c₄ c₆:ℝ) (k:Fin 3) (w:B→ℂ) (hw:gauss leg w)
    (unit:star w ⬝ᵥw=1):
    star (onlyChild κ₁ k w) ⬝ᵥ(constraint β κ₁ κ₄ κ₆ c₄ c₆*ᵥonlyChild κ₁ k w)=
    ((scale β κ₆*realLevel c₆ k*(mass k*κ₁^2):ℝ):ℂ):=by
  rw [onlyChild,constraint,fromBlocks_mulVec,Function.star_sumElim,sumElim_dotProduct_sumElim]
  change star (0:B→ℂ) ⬝ᵥ(_+_) +star (child κ₁ k w) ⬝ᵥ(creator κ₁*ᵥ0+childDiag β κ₆ c₆*ᵥchild κ₁ k w)=_
  rw [star_zero,zero_dotProduct,zero_add,mulVec_zero,zero_add,new_channel _ _ _ _ _ _ hw,
    dotProduct_smul,smul_eq_mul,child,born_norm_squared _ _ _ hw unit,dval,level_real]
  push_cast;rfl
theorem variance_obstruction (β κ₁ κ₄ κ₆ c₄:ℝ) (c₆:ℕ) (hc:6≤c₆) (h1:κ₁≠0) (h6:0<κ₆):
    ¬(constraint β κ₁ κ₄ κ₆ c₄ c₆).PosSemidef:=by
  intro h
  have t:=((RCLike.nonneg_iff.mp (h.dotProduct_mulVec_nonneg (onlyChild κ₁ 2 witness))).1)
  rw [child_rayleigh _ _ _ _ _ _ _ _ valid_witness.1 valid_witness.2] at t
  change 0 ≤ scale β κ₆*realLevel c₆ 2*(mass 2*κ₁^2) at t
  have hs:0<scale β κ₆:=by unfold scale SpecialLoop.rweight;positivity
  have hm:0 < mass 2*κ₁^2:=mul_pos (by norm_num [mass]) (sq_pos_of_ne_zero h1)
  have hc':cut 2<c₆:=by simpa [cut] using (show 5<c₆ by omega)
  have hn:=((level_sign c₆ (by omega) 2).2).mpr hc'
  exact (not_le_of_gt (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hs hn) hm)) t
theorem no_unrestricted_root (β κ₁ κ₄ κ₆ c₄:ℝ) (c₆:ℕ) (hc:6≤c₆) (h1:κ₁≠0) (h6:0<κ₆):
    ¬∃P:Mat (B⊕Rows),P.IsHermitian ∧ P*P=constraint β κ₁ κ₄ κ₆ c₄ c₆:=by
  rintro ⟨P,hP,H⟩
  have t:=posSemidef_conjTranspose_mul_self P;rw [hP.eq,H] at t
  exact variance_obstruction _ _ _ _ _ _ hc h1 h6 t
def negativeProbability (c:ℕ):ℝ:=
  ∑k:Fin 3,if realLevel c k<0 then mass k/12 else 0
theorem negative_fraction (c:ℕ) (hc:0<c):negativeProbability c=
    if c≤5 then 0 else if c=6 then 9/16 else if c≤8 then 11/16 else 1:=by
  have h(k:Fin 3): (if realLevel c k<0 then mass k/12 else 0)=if cut k<c then mass k/12 else 0:=by
    by_cases t:cut k<c
    · simp [t,(level_sign c hc k).2.mpr t]
    · have n:¬realLevel c k<0:=fun h=>t ((level_sign c hc k).2.mp h);simp [n,t]
  unfold negativeProbability;simp only [h,Fin.sum_univ_three]
  rcases le_or_gt c 5 with a|a
  · have h6:¬6<c:=by omega
    have h8:¬8<c:=by omega
    norm_num [cut,mass,a,h6,h8,not_lt.mpr a]
  rcases eq_or_ne c 6 with rfl|b
  · norm_num [cut,mass]
  rcases le_or_gt c 8 with e|e
  · have d:6<c:=by omega
    norm_num [cut,mass,not_le.mpr a,a,b,e,d,not_lt.mpr e]
  · have d:6<c:=by omega
    norm_num [cut,mass,not_le.mpr a,a,b,e,d,not_le.mpr e]
#print axioms child_rayleigh
#print axioms no_unrestricted_root
#print axioms negative_fraction
end
end LQG.Canonical.ChildOpen
