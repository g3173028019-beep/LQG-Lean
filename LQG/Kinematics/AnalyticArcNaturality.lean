import LQG.Kinematics.GeneralAnalyticSurface
/-! Naturality of the true multi-contact flux on a carrier. Matched
parameterizations, matched signed scalar field and puncture profile,
and matched subedge holonomies imply equality after the transformation
regardless of the number of crossings or endpoint degeneracies. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Flux
open PL Set Filter
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
variable {S T:Level} {c d:AnalyticCurve}
private theorem eq_contacts (e:height S c=height T d) (s t:ℝ):contacts S (c,s,t)=contacts T (d,s,t):=by
  have eq:contained S c ↔ contained T d:=by unfold contained;rw [e]
  by_cases a:contained S c
  · have b:=eq.mp a;simp only [contacts,show contained S (c,s,t).1 from a,show contained T (d,s,t).1 from b,dif_pos]
  have b:¬contained T d:=mt eq.mpr a
  ext p;rw [is_contact (q:=(c,s,t)) a,is_contact (q:=(d,s,t)) b];change p∈uIcc s t ∧ height S c p=0 ↔ p∈uIcc s t ∧ height T d p=0;rw [e]
private theorem act_same (e:height S c=height T d) (u p:ℝ):active S p (c,u) ↔ active T p (d,u):=by
  change (¬(height S c=fun _=>0) ∧ height S c p=0 ∧ (u<p ∧ (∀ᶠ t in nhdsWithin p (Iio p),0<height S c t) ∨ p<u ∧ (∀ᶠ t in nhdsWithin p (Ioi p),0<height S c t))) ↔ _
  rw [e];rfl
def SameCarrier (c d:AnalyticCurve) (a b:Edge→SU2):Prop:=∀s t,a (arc c s t)=b (arc d s t)
theorem pulse_same (eq:height S c=height T d) {h k:Point→SU2} (H:∀p,h (aSite c p)=k (aSite d p))
    {a b:Edge→SU2} (B:SameCarrier c d a b) (p:ℝ):SameCarrier c d (pulse S p h a) (pulse T p k b):=by
  intro s t
  by_cases l:active S p (c,s) <;> by_cases r:active S p (c,t) <;>
    simp only [arc,pulse,←act_same eq s p,←act_same eq t p,l,r,ite_true,ite_false,insertAt]
  all_goals try exact B s t
  all_goals have x:a (.inr (c,s,p))=b (.inr (d,s,p)):=B s p
  all_goals have y:a (.inr (c,p,t))=b (.inr (d,p,t)):=B p t
  all_goals rw [x,y,H p]
theorem batch_same (eq:height S c=height T d) {h k:Point→SU2} (H:∀p,h (aSite c p)=k (aSite d p))
    {a b:Edge→SU2} (B:SameCarrier c d a b) (P:List ℝ):SameCarrier c d (batch S h P a) (batch T k P b):=by
  induction P with | nil=>exact B | cons p ps ih=>exact pulse_same eq H ih p
theorem carrier_natural (eq:height S c=height T d) {h k:Point→SU2} (H:∀p,h (aSite c p)=k (aSite d p))
    {a b:Edge→SU2} (B:SameCarrier c d a b):SameCarrier c d (all S h a) (all T k b):=by
  intro s t
  change batch S h ((contacts S (c,s,t)).sort (·≤·)) a (arc c s t)=batch T k ((contacts T (d,s,t)).sort (·≤·)) b (arc d s t)
  rw [eq_contacts eq s t];exact batch_same eq H B _ s t
#print axioms carrier_natural
end LQG.Kinematics.Graph.Curved.Flux
