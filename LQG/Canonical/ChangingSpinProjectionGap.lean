import LQG.Canonical.ChangingSpinProjectionBracket
/-! Strictly above the rational upper threshold, the positive signed
Hamiltonian has an explicit uniform lower GAP (before taking a square
root), independent of the word section and test packet. -/
namespace LQG.Canonical.PositiveEnvelope
open Lean.Grind Std ConeHP ConePencil SpinForm
variable {R:Type}[Field R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
private theorem site_min {J:RatLift R}(Q:Roots J)(t:Nat):onSite Q 0≤onSite Q t:=by
  have tv:0≤(t:Rat):=Rat.natCast_nonneg
  have sq:0≤(t:Rat)*(t:Rat):=Rat.mul_nonneg tv tv
  have rat:cas 1≤cas (t+1):=by
    unfold cas;rw [Rat.natCast_add,Rat.natCast_ofNat];grind
  have l:=J_mono J _ _ rat
  rw [←Q.square _ (cas_nneg _),←Q.square _ (cas_nneg _)] at l
  exact sqrt_order _ _ (Q.nonneg _ (cas_nneg _)) l
theorem wall_pos {J:RatLift R}(Q:Roots J):0<onSite Q 0:=by
  have c:=J_mul_pos J (cas 1) (by decide +kernel)
  have sq:=Q.square (cas 1) (cas_nneg _)
  have nn:=Q.nonneg (cas 1) (cas_nneg _)
  change 0<Q.magnitude (cas 1)
  apply Classical.byContradiction;intro no
  have z:Q.magnitude (cas 1)=0:=by grind
  rw [z] at sq;grind
private theorem mass_floor {J:RatLift R}(Q:Roots J)(n t:Nat)(f:V n→R):
    onSite Q 0*mass nextT n t f≤weighted nextT (onSite Q) n t f:=by
  induction n generalizing t with
  | zero=>
    have q:=OrderedRing.mul_le_mul_of_nonneg_right (site_min Q t) (OrderedRing.sq_nonneg (a:=f .root))
    dsimp only [mass,weighted];grind
  | succ n ih=>
    have a:=ih (nextT t true) (fun p=>f (.child true p))
    have b:=ih (nextT t false) (fun p=>f (.child false p))
    have q:=OrderedRing.mul_le_mul_of_nonneg_right (site_min Q t) (OrderedRing.sq_nonneg (a:=f .root))
    dsimp only [mass,weighted] at *;grind
theorem real_gap {J:RatLift R}(Q:Roots J)(g:R)(hi:J.f gHi≤g)(n t:Nat)(f:V n→R):
    (g-J.f gHi)*onSite Q 0*mass nextT n t f≤eng Q g n t f:=by
  have pos:=positive_form Q (J.f gHi) (Std.le_refl _) n t f
  have r:=OrderedRing.mul_nonneg (Preorder.le_of_lt (inverseCharge_spec J t).1) (OrderedRing.sq_nonneg (a:=f .root))
  have d:=OrderedRing.mul_le_mul_of_nonneg_left (mass_floor Q n t f) (show 0≤g-J.f gHi by grind)
  dsimp only [eng,energy] at pos ⊢;grind
theorem complex_gap {J:RatLift R}(Q:Roots J)(g:R)(hi:J.f gHi≤g)(n t:Nat)(f:V n→R×R):
    (g-J.f gHi)*onSite Q 0*normC n f≤(expectationC nextT (onSite Q) (signed Q) g n t f).1:=by
  have a:=real_gap Q g hi n t (rx f);have b:=real_gap Q g hi n t (ix f)
  rw [expectation_split,norm_split nextT n t];change _≤eng Q g n t (rx f)+eng Q g n t (ix f);grind
#print axioms complex_gap
end LQG.Canonical.PositiveEnvelope
