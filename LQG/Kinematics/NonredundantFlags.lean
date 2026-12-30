import LQG.Kinematics.AnalyticCarrierLines
import LQG.Kinematics.IndependentHaarUnion
/-! Physical flag compression: one independent Haar frame at each
true carrier-parameter incidence, not at every off-line auxiliary seed.
Its relative transports reproduce the existing mixed AL law exactly. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas
open PL MeasureTheory
open Infinite (edgeLaw)
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
def curved:(j:Track)→(¬linear j)→AnalyticCurve
  | .X c,h=>c.asCurve h
  | .Y ..,h=>False.elim (h trivial)
  | .Z ..,h=>False.elim (h trivial)
theorem curved_track (j:Track) (h:¬linear j):Track.X (XGraph.ofCurve (curved j h))=j:=by
  cases j with | X c=>rfl | Y x m b=>exact False.elim (h trivial) | Z x y=>exact False.elim (h trivial)
theorem curved_point (j:Track) (h:¬linear j) (t:ℝ):aSite (curved j h) t=point j t:=by
  exact congrArg (fun k=>point k t) (curved_track j h)
abbrev Inc:=Track×ℝ
def index (p:Inc):PL.Flag⊕Flags:=if h:linear p.1 then .inl (lineSpace p.1,point p.1 p.2) else .inr (curved p.1 h,p.2)
theorem index_inj:Function.Injective index:=by
  rintro ⟨j,s⟩ ⟨k,t⟩ eq
  by_cases a:linear j <;> by_cases b:linear k
  · have E:(lineSpace j,point j s)=(lineSpace k,point k t):=Sum.inl.inj (by simpa only [index,dif_pos a,dif_pos b] using eq:Sum.inl (lineSpace j,point j s)=(Sum.inl (lineSpace k,point k t):PL.Flag⊕Flags))
    have L:=congrArg Prod.fst E
    have tr:j=k:=support_injective ((linear_support a).trans ((congrArg SetLike.coe L).trans (linear_support b).symm))
    subst k;exact Prod.ext rfl (point_inj j (congrArg Prod.snd E))
  · simp only [index,dif_pos a,dif_neg b,reduceCtorEq] at eq
  · simp only [index,dif_neg a,dif_pos b,reduceCtorEq] at eq
  · have E:(curved j a,s)=(curved k b,t):=Sum.inr.inj (by simpa only [index,dif_neg a,dif_neg b] using eq:Sum.inr (curved j a,s)=(Sum.inr (curved k b,t):PL.Flag⊕Flags))
    have c:=congrArg Prod.fst E
    exact Prod.ext ((curved_track j a).symm.trans ((congrArg (fun z=>Track.X (XGraph.ofCurve z)) c).trans (curved_track k b))) (congrArg (fun q:Flags=>q.2) E)
def bank (v:Seed) (i:Inc):=Infinite.merge v (index i)
theorem bank_law:MeasurePreserving bank seedLaw (edgeLaw Inc):=
  (Cubic.reindex ⟨index,index_inj⟩).comp (Infinite.merge_law PL.Flag Flags)
def track:Edge→Track
  | .inl (s,t)=>straight s t
  | .inr (c,_,_)=>.X (XGraph.ofCurve c)
def initial (e:Edge):ℝ:=coord (track e) (start e)
def terminal (e:Edge):ℝ:=coord (track e) (finish e)
theorem end_points (e:Edge):point (track e) (initial e)=start e ∧ point (track e) (terminal e)=finish e:=by
  rcases e with ⟨s,t⟩|⟨c,s,t⟩;exact marks s t;exact ⟨rfl,rfl⟩
def observe (w:Inc→SU2) (e:Edge):SU2:=(w (track e,initial e))⁻¹*w (track e,terminal e)
theorem observe_bank (v:Seed):observe (bank v)=connection v:=by
  funext e;rcases e with ⟨p,q⟩|⟨c,s,t⟩
  · by_cases eq:p=q
    · subst q;simp [observe,initial,terminal,start,finish,connection,PL.unit]
    · let j:=straight p q;have lin:linear j:=is_linear p q
      have E:point j (coord j p)=p:=(marks p q).1
      have F:point j (coord j q)=q:=(marks p q).2
      have L:lineSpace j=carrier p q:=straight_carrier eq
      change (Infinite.merge v (index (j,coord j p)))⁻¹*Infinite.merge v (index (j,coord j q))=PL.field v.1 (p,q)
      simp only [index,dif_pos lin,Infinite.merge,Sum.elim_inl,L,E,F,field,ends,Bool.false_eq_true,if_false,if_true] <;> rfl
  · have nonlin:¬linear (.X (XGraph.ofCurve c)):=c.nonlinear
    change (Infinite.merge v (index (.X (XGraph.ofCurve c),s)))⁻¹*Infinite.merge v (index (.X (XGraph.ofCurve c),t))=(v.2 (c,s))⁻¹*v.2 (c,t)
    simp only [index,dif_neg nonlin];rfl
theorem observe_meas:Measurable observe:=measurable_pi_iff.mpr (fun e=>(measurable_pi_apply (track e,initial e)).inv.mul (measurable_pi_apply (track e,terminal e)))
theorem observe_law:MeasurePreserving observe (edgeLaw Inc) Curved.law:=by
  refine ⟨observe_meas,?_⟩;rw [←bank_law.map_eq,Measure.map_map observe_meas bank_law.measurable,
    show observe ∘ bank=connection from funext observe_bank,connection_law.map_eq]
#print axioms bank_law
#print axioms observe_law
end LQG.Kinematics.Graph.Curved.Atlas
