import LQG.Kinematics.CurvedAnalyticFlux
/-! On every elementary arc without an interior contact the complete
analytic action has independent, explicitly oriented endpoint factors.
This is a local characteristic property, not a phase attached to an
unsplit whole path. It includes surface endpoints and tip tangencies. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Flux
open PL Set Finset
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
def factor (S:Level) (h:Point→SU2) (c:AnalyticCurve) (p t:ℝ):SU2:=
  if active S p (c,t) then h (aSite c p) else 1
theorem pin_false (S:Level) (c:AnalyticCurve) (s:ℝ):¬active S s (c,s):=pinned S s (c,s)
theorem at_source (S:Level) (h:Point→SU2) (a:Edge→SU2) (c:AnalyticCurve) (s t:ℝ) (unit:a (arc c s s)=1):
    pulse S s h a (arc c s t)=factor S h c s t*a (arc c s t):=by
  by_cases act:active S s (c,t)
  · rw [enters (pin_false S c s) act];simp [insertAt,unit,factor,act]
  · rw [same (iff_of_false (pin_false S c s) act)];simp [factor,act]
theorem at_target (S:Level) (h:Point→SU2) (a:Edge→SU2) (c:AnalyticCurve) (s t:ℝ) (unit:a (arc c t t)=1):
    pulse S t h a (arc c s t)=a (arc c s t)*(factor S h c t s)⁻¹:=by
  by_cases act:active S t (c,s)
  · rw [exits act (pin_false S c t)];simp [insertAt,unit,factor,act]
  · rw [same (iff_of_false act (pin_false S c t))];simp [factor,act]
theorem contacts_endpoints {S:Level} {c:AnalyticCurve} {s t:ℝ} (st:s<t)
    (adapted:∀x∈Ioo s t, x∉contacts S (c,s,t)):contacts S (c,s,t)⊆{s,t}:=by
  intro x hx
  by_cases all:contained S c
  · simp [contacts,all] at hx
  obtain ⟨reg,_⟩:=(is_contact all).mp hx
  change x∈uIcc s t at reg;rw [uIcc_of_le st.le] at reg
  rcases eq_or_lt_of_le reg.1 with eq|sx
  · simp [←eq]
  rcases eq_or_lt_of_le reg.2 with eq|xt
  · simp [eq]
  exact False.elim (adapted x ⟨sx,xt⟩ hx)
theorem link (S:Level) (h:Point→SU2) (a:Edge→SU2) (c:AnalyticCurve) {s t:ℝ} (st:s<t)
    (adapted:∀x∈Ioo s t, x∉contacts S (c,s,t)) (us:a (arc c s s)=1) (ut:a (arc c t t)=1):
    all S h a (arc c s t)=factor S h c s t*a (arc c s t)*(factor S h c t s)⁻¹:=by
  have F:=finite_reduction (S:=S) (c,s,t) {s,t} (contacts_endpoints st adapted) h a
  have sort:({s,t}:Finset ℝ).sort=[s,t]:=by
    rw [Finset.sort_insert (h₁:=by intro x hx;obtain rfl:=Finset.mem_singleton.mp hx;exact st.le) (h₂:=by simp [st.ne])]
    simp
  change batch S h (contacts S (c,s,t)).sort a (arc c s t)=_
  change batch S h ({s,t}:Finset ℝ).sort a (arc c s t)=batch S h (contacts S (c,s,t)).sort a (arc c s t) at F
  rw [←F,sort]
  change pulse S s h (pulse S t h a) (arc c s t)=_
  have pinUnit:pulse S t h a (arc c s s)=1:=(same Iff.rfl _ _).trans us
  rw [at_source _ _ _ _ _ _ pinUnit,at_target _ _ _ _ _ _ ut,mul_assoc]
def seedAll (S:Level) (h:Point→SU2) (v:Seed):Seed:=(v.1,fun (p:Flags)=>all S h (connection v) (arc p.1 0 p.2))
theorem realizedAll (S:Level) (h:Point→SU2) (v:Seed):
    all S h (connection v)=connection (seedAll S h v):=by
  funext e;rcases e with e|⟨c,s,t⟩
  · rfl
  · have eq:=join S h v c 0 s t
    change all S h (connection v) (arc c s t)=(all S h (connection v) (arc c 0 s))⁻¹*all S h (connection v) (arc c 0 t)
    rw [←eq,inv_mul_cancel_left]
#print axioms at_source
#print axioms link
#print axioms realizedAll
end LQG.Kinematics.Graph.Curved.Flux
