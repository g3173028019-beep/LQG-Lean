import LQG.Canonical.ChangingSpinVariationalForm
import LQG.Canonical.ChangingSpinPhysicalUV
import LQG.Canonical.ChangingSpinRateReduction
/-! Discharging the form hypotheses with the original real square-root
hoppings. t denotes 2j−1 so no unphysical spin-zero channel is included.
Only nonnegative square roots of the actual rational squared coefficients
are needed; this also works over an ordered real-closed number field. -/
namespace LQG.Canonical.SpinForm
open Lean.Grind Std ConeHP
variable {R:Type}[Field R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
structure Roots (J:RatLift R) where
  magnitude:Rat→R
  square:∀q,0≤q→(magnitude q)^2=J.f q
  nonneg:∀q,0≤q→0≤magnitude q
/-- Only magnitude/square/nonneg are used; no free hopping parameters. -/
def nextT(t:Nat)(b:Bool):Nat:=ShellRates.next (t+1) b-1
def cas(s:Nat):Rat:=(s:Rat)*((s:Rat)+2)/4
def total(s:Nat):Rat:=ShellRates.rate s true+ShellRates.rate s false
def onSite {J:RatLift R}(Q:Roots J)(t:Nat):R:=Q.magnitude (cas (t+1))
def outgoing {J:RatLift R}(Q:Roots J)(t:Nat):R:=Q.magnitude (total (t+1))
def signed {J:RatLift R}(Q:Roots J)(t:Nat)(b:Bool):R:=
  if b then -Q.magnitude (ShellRates.rate (t+1) true) else Q.magnitude (ShellRates.rate (t+1) false)

theorem J_zero (J:RatLift R):J.f 0=0:=by
  have h:=J.plus 0 0;simp only [Rat.zero_add] at h;grind
theorem J_mono (J:RatLift R)(a b:Rat)(h:a≤b):J.f a≤J.f b:=by
  have d:0≤b-a:=by grind
  have p:=J.nn _ d;have e:=J.plus (b-a) a
  rw [show b-a+a=b by grind] at e;grind
theorem J_mul_pos (J:RatLift R)(p:Rat)(h:0<p):0<J.f p:=by
  have n:=J.nn p (Rat.le_of_lt h)
  have e: J.f p*J.f p⁻¹=1:=by rw [←J.times,Rat.mul_inv_cancel p (Rat.ne_of_gt h),J.one]
  apply Classical.byContradiction;intro no
  have z:J.f p=0:=by grind
  rw [z,Semiring.zero_mul] at e;grind
theorem sqrt_order (x y:R)(hy:0≤y)(h:x^2≤y^2):x≤y:=by
  apply Classical.byContradiction;intro n
  have gt:y<x:=by grind
  have p:0<x+y:=by grind
  have t:=OrderedRing.mul_lt_mul_of_pos_right gt p;grind
theorem cas_nneg(s:Nat):0≤cas s:=by
  have s0:0≤(s:Rat):=Rat.natCast_nonneg
  unfold cas;have h:=Rat.mul_nonneg s0 (show 0≤(s:Rat)+2 by grind);grind
theorem total_pos(s:Nat):0<total s:=by
  have p:=ShellRates.all_positive s true;have q:=ShellRates.all_positive s false
  dsimp only [total];grind

theorem on_bounds {J:RatLift R}(Q:Roots J)(s:Nat):
    J.f ((s:Rat)/2)≤Q.magnitude (cas s) ∧ Q.magnitude (cas s)≤J.f (((s:Rat)+1)/2):=by
  let a:Rat:=(s:Rat)/2;let b:Rat:=((s:Rat)+1)/2
  have ra:0≤(s:Rat):=Rat.natCast_nonneg
  have b0:0≤b:=by dsimp [b];grind
  have qa:a*a≤cas s:=by dsimp [a,cas];grind
  have qb:cas s≤b*b:=by dsimp [b,cas];grind
  have l:=J_mono J _ _ qa;have r:=J_mono J _ _ qb
  rw [J.times] at l;rw [J.times] at r
  have sq:=Q.square (cas s) (cas_nneg s)
  exact ⟨sqrt_order _ _ (Q.nonneg _ (cas_nneg s)) (by grind),sqrt_order _ _ (J.nn _ b0) (by grind)⟩

theorem coefficients {J:RatLift R}(Q:Roots J):
    (∀t,0<outgoing Q t) ∧ (∀t,(outgoing Q t)^2=(signed Q t true)^2+(signed Q t false)^2) ∧
    (∀t,outgoing Q t≤onSite Q t) ∧ (∀t b,outgoing Q t≤onSite Q (nextT t b)+1) ∧
    (∀t,1≤t→outgoing Q t=onSite Q t):=by
  have here(t:Nat):outgoing Q t≤onSite Q t:=by
    have T:total (t+1)≤cas (t+1):=by
      cases t with
      | zero=>decide +kernel
      | succ k=>rw [total,ShellRates.local_total,ite_eq_right (by omega)];exact Rat.le_refl
    apply sqrt_order _ _ (Q.nonneg _ (cas_nneg _))
    change (Q.magnitude (total (t+1)))^2≤(Q.magnitude (cas (t+1)))^2
    rw [Q.square _ (Rat.le_of_lt (total_pos _)),Q.square _ (cas_nneg _)]
    exact J_mono J _ _ T
  refine ⟨?_,?_,here,?_,?_⟩
  · intro t
    have s:=Q.square _ (Rat.le_of_lt (total_pos (t+1)))
    have p:=J_mul_pos J _ (total_pos (t+1))
    have nn:=Q.nonneg _ (Rat.le_of_lt (total_pos (t+1)))
    change 0<Q.magnitude (total (t+1))
    apply Classical.byContradiction;intro h
    have z:Q.magnitude (total (t+1))=0:=by grind
    rw [z] at s;grind
  · intro t
    simp only [outgoing,signed,Bool.false_eq_true,ite_false,ite_true]
    have e:=Q.square _ (Rat.le_of_lt (total_pos (t+1)))
    rw [total,J.plus] at e
    have u:=Q.square _ (Rat.le_of_lt (ShellRates.all_positive (t+1) true))
    have v:=Q.square _ (Rat.le_of_lt (ShellRates.all_positive (t+1) false))
    change (Q.magnitude (total (t+1)))^2=_
    rw [show (Q.magnitude (total (t+1)))^2=J.f (total (t+1)) from Q.square _ (Rat.le_of_lt (total_pos _)),
      total,J.plus,←u,←v];grind
  · intro t b
    have s:=Std.le_trans (here t) (on_bounds Q (t+1)).2
    have low: J.f (((nextT t b+1:Nat):Rat)/2)≤onSite Q (nextT t b):=(on_bounds Q _).1
    have rel:t+1≤(nextT t b+1)+1:=by
      unfold nextT ShellRates.next;cases b <;>simp <;>omega
    have h:=Rat.natCast_le_natCast.mpr rel
    simp only [Rat.natCast_add,Rat.natCast_ofNat] at h
    let c:Rat:=((t+1:Nat):Rat)
    let d:Rat:=((nextT t b+1:Nat):Rat)
    have hv:(c+1)/2≤d/2+1:=by dsimp [c,d];simp only [Rat.natCast_add,Rat.natCast_ofNat];grind
    have ww:=J_mono J _ _ hv;rw [J.plus,J.one] at ww
    change J.f ((c+1)/2)≤_ at ww
    change outgoing Q t≤onSite Q (nextT t b)+1
    grind
  · intro t h
    dsimp only [outgoing,onSite,total,cas]
    rw [ShellRates.local_total,ite_eq_right (by omega)]

#print axioms coefficients
end LQG.Canonical.SpinForm
