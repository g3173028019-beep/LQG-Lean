import LQG.Geometry.SchwingerHighestNorm
/-! Elementary rank-one up-transition calculation in auxiliary symmetric
spinors. Starting with the highest magnetic matrix element, the Cartan
and ladder commutators determine all three component multipliers.
Two vector blocks contract their crossed dot to the true squared bracket,
not a fitted reduced matrix element. -/
namespace LQG.Geometry.AuxiliaryVectorSymbol
open Lean.Grind Std
theorem band (d t s:Nat) (T:Rat) (H:((d:Rat)+2-2*(s:Rat))*T-T*((d:Rat)-2*(t:Rat))=2*T) :
 s=t ∨ T=0 := by
 by_cases hz:T=0
 · exact Or.inr hz
 · left
   have e:((s:Rat)-(t:Rat))*T=0:=by grind
   have a:=Field.mul_inv_cancel hz
   have z:=congrArg (fun q:Rat=>q*T⁻¹) e
   have rEq:(s:Rat)=(t:Rat):=by
    calc _=((s:Rat)-(t:Rat))*(T*T⁻¹)+(t:Rat):=by rw [a];grind
         _=_:=by grind
   exact Rat.natCast_inj.mp rEq

/-- The component t indexes X^(d−t)Y^t. At t=d the formal next
coefficient has zero multiplier and need not be specified. -/
theorem all_components (d:Nat) (p z m:Nat→Rat) (c:Rat)
 (top:p 0=c)
 (same:∀t,t<d→((t:Rat)+1)*p (t+1)=((t:Rat)+1)*p t)
 (lower:∀t,t≤d→ -2*z t=((d:Rat)+2-t)*p t-((d:Rat)-t)*p (t+1))
 (bottom:∀t,t≤d→m t=((d:Rat)+1-t)*z t-((d:Rat)-t)*z (t+1)):
 ∀t,t≤d→p t=c ∧ z t= -c ∧ m t= -c := by
 have P (t:Nat) (h:t≤d):p t=c:=by
  induction t with
  | zero=>exact top
  | succ t ih=>
   have f:=same t (by omega);have p0:=OrderedRing.natCast_nonneg (R:=Rat) (a:=t)
   have e:((t:Rat)+1)≠0:=by grind
   have k:=Field.mul_inv_cancel e
   have y:=congrArg (fun z:Rat=>z*((t:Rat)+1)⁻¹) f
   have pr:=ih (by omega)
   calc _=p (t+1)*(((t:Rat)+1)*((t:Rat)+1)⁻¹):=by rw [k];grind
        _=p t*(((t:Rat)+1)*((t:Rat)+1)⁻¹):=by grind
        _=c:=by rw [k,pr];grind
 have Z (t:Nat) (h:t≤d):z t= -c:=by
   have la:=lower t h;have sep:=P t h
   by_cases ends:t=d
   · subst d;grind
   · have nxt:=P (t+1) (by omega);grind
 intro t h;refine ⟨P t h,Z t h,?_⟩
 have l:=bottom t h;have sep:=Z t h
 by_cases ends:t=d
 · subst d;grind
 · have nxt:=Z (t+1) (by omega);grind

/-- This is exactly the scalar dot in spherical raising, Cartan and
lowering components, with twice the expression to avoid division by 2. -/
theorem crossed_dot {R:Type} [CommRing R] (a b x y z w:R):
 2*((-a*x*y)*(-b*z*w))+(a*x^2)*(-b*w^2)+(-a*y^2)*(b*z^2)=
 -(a*b)*(x*w-y*z)^2 := by grind

#print axioms all_components
#print axioms crossed_dot
end LQG.Geometry.AuxiliaryVectorSymbol
