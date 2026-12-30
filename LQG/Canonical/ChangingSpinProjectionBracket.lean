import LQG.Canonical.ChangingSpinPositiveEnvelope
import LQG.Canonical.ChangingSpinComplexThreshold
/-! A nonnegative form on EVERY finite word section for all g≥41/20,
not just a lower bound up to an additive constant. Together with the
negative packet at g=203/100, this brackets the positivity threshold to
(2.03, 2.05]. The semibounded threshold was exactly 2. -/
namespace LQG.Canonical.PositiveEnvelope
open Lean.Grind Std ConeHP ConePencil SpinForm RiccatiTrial
variable {R:Type}[Field R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
private theorem Jsq(J:RatLift R)(q:Rat): J.f (q^2)=(J.f q)^2:=by rw [show q^2=q*q by grind,J.times];grind
private theorem hop2{J:RatLift R}(Q:Roots J)(t:Nat)(b:Bool):(signed Q t b)^2=J.f (ShellRates.rate (t+1) b):=by
  have e:=Q.square _ (Rat.le_of_lt (ShellRates.all_positive (t+1) b))
  cases b <;>simp only [signed,ite_true,ite_false,Bool.false_eq_true] <;>grind
abbrev edgeCharge(J:RatLift R)(t:Nat):R:=J.f (charge (t+1))
def inverseCharge(J:RatLift R)(t:Nat):R:=J.f ((charge (t+1))⁻¹)
private theorem step_label(t:Nat)(b:Bool):ShellRates.next (t+1) b=nextT t b+1:=by
  unfold nextT ShellRates.next;cases b <;>simp <;>omega
theorem inverseCharge_spec(J:RatLift R)(t:Nat):0<edgeCharge J t ∧ edgeCharge J t * inverseCharge J t=1:=by
  have q:=charge_pos (t+1) (by omega)
  have i:=Rat.mul_inv_cancel (charge (t+1)) (Rat.ne_of_gt q)
  refine ⟨J_mul_pos J _ q,?_⟩
  change J.f _*J.f _=1;rw [←J.times,i,J.one]
theorem physical_budget{J:RatLift R}(Q:Roots J)(g:R)(hi:J.f gHi≤g)(t:Nat):
    edgeCharge J t + (signed Q t true)^2*inverseCharge J (nextT t true) +
      (signed Q t false)^2*inverseCharge J (nextT t false) ≤ g*onSite Q t:=by
  have sq:=global_budget (t+1) (by omega)
  have u:=J_mono J _ _ sq
  rw [Jsq,J.times,Jsq,←Q.square _ (cas_nneg (t+1))] at u
  have gp:=J_mul_pos J gHi (by decide +kernel)
  have d:=Q.nonneg (cas (t+1)) (cas_nneg _)
  have v:J.f (budget (t+1))≤J.f gHi*onSite Q t:=by
    apply sqrt_order _ _ (OrderedRing.mul_nonneg (Preorder.le_of_lt gp) d)
    grind
  have monot:=OrderedRing.mul_le_mul_of_nonneg_right hi d
  unfold budget at v
  rw [J.plus,J.plus,J.times,J.times,←hop2 Q,←hop2 Q,step_label _ true,step_label _ false] at v
  exact Std.le_trans v monot
private theorem edge_square(a x y μ ν:R)(pos:0<μ)(recip:μ*ν=1):
    0≤μ*y^2+2*a*x*y+a^2*ν*x^2:=by
  have s:0≤(μ*y+a*x)^2:=OrderedRing.sq_nonneg
  have e:=congrArg (fun u:R=>a^2*x^2*u) recip
  apply Classical.byContradiction;intro no
  have b:=OrderedRing.mul_lt_mul_of_pos_left (show μ*y^2+2*a*x*y+a^2*ν*x^2<0 by grind) pos
  grind
theorem positive_form {J:RatLift R}(Q:Roots J)(g:R)(hi:J.f gHi≤g)(n t:Nat)(f:V n→R):
    edgeCharge J t*(f .root)^2≤eng Q g n t f:=by
  have bud:=physical_budget Q g hi t
  have ip(b:Bool):0≤inverseCharge J (nextT t b):=by
    have r:=inverseCharge_spec J (nextT t b)
    apply Classical.byContradiction;intro no
    have neg:=OrderedRing.mul_lt_mul_of_pos_left (show inverseCharge J (nextT t b)<0 by grind) r.1;grind
  induction n generalizing t with
  | zero=>
    have a:=OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a:=signed Q t true)) (ip true)
    have b:=OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a:=signed Q t false)) (ip false)
    have s:=OrderedRing.mul_le_mul_of_nonneg_right (show edgeCharge J t≤g*onSite Q t by grind) (OrderedRing.sq_nonneg (a:=f .root))
    dsimp only [eng,energy,weighted,hopping];grind
  | succ n ih=>
    let h:=fun b(q:V n)=>f (.child b q)
    have l:=ih (nextT t true) (h true) (physical_budget Q g hi _) (by intro b;exact J.nn _ (Rat.le_of_lt (Rat.inv_pos.mpr (charge_pos _ (by omega)))))
    have r:=ih (nextT t false) (h false) (physical_budget Q g hi _) (by intro b;exact J.nn _ (Rat.le_of_lt (Rat.inv_pos.mpr (charge_pos _ (by omega)))))
    have x(b:Bool):0≤edgeCharge J (nextT t b)*(h b .root)^2+2*signed Q t b*(f .root)*(h b .root)+
        (signed Q t b)^2*inverseCharge J (nextT t b)*(f .root)^2:=
      edge_square _ _ _ _ _ (inverseCharge_spec J _).1 (inverseCharge_spec J _).2
    have p:=x true;have q:=x false
    have comp:=OrderedRing.mul_le_mul_of_nonneg_right bud (OrderedRing.sq_nonneg (a:=f .root))
    dsimp only [eng,energy] at l r;dsimp only [eng,energy,weighted,hopping];dsimp only [h] at l r p q;grind
theorem positive_complex {J:RatLift R}(Q:Roots J)(g:R)(hi:J.f gHi≤g)(n t:Nat)(f:V n→R×R):
    0≤(expectationC nextT (onSite Q) (signed Q) g n t f).1:=by
  have l:=positive_form Q g hi n t (rx f);have r:=positive_form Q g hi n t (ix f)
  have a:=OrderedRing.mul_nonneg (Preorder.le_of_lt (inverseCharge_spec J t).1) (OrderedRing.sq_nonneg (a:=rx f .root))
  have b:=OrderedRing.mul_nonneg (Preorder.le_of_lt (inverseCharge_spec J t).1) (OrderedRing.sq_nonneg (a:=ix f .root))
  rw [expectation_split];change 0≤eng Q g n t (rx f)+eng Q g n t (ix f);grind
#print axioms positive_form
#print axioms positive_complex
end LQG.Canonical.PositiveEnvelope
