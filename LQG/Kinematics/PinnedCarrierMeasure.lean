import LQG.Kinematics.FreshFlagIndependence
import LQG.Kinematics.GlobalAnalyticRelabel
/-! Remove the redundant left frame on every maximal carrier at once.
Relative holonomies from parameter 0 to every other marked point are
jointly iid Haar, without countability assumptions on the carrier set. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Pin
open PL MeasureTheory MeasureTheory.Measure
open Infinite (edgeLaw)
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
abbrev Nonzero:= {t:ℝ // t≠0}
abbrev Flag:=Track×Nonzero
abbrev Seed:=Flag→SU2
abbrev NZLaw:=edgeLaw Flag
def split:Inc→Track⊕Flag:=fun i=>if h:i.2=0 then Sum.inl i.1 else Sum.inr (i.1,⟨i.2,h⟩)
def join:Track⊕Flag→Inc
  | .inl c=>(c,0)
  | .inr i=>(i.1,i.2.val)
theorem join_split (i:Inc):join (split i)=i:=by rcases i with ⟨c,t⟩;by_cases h:t=0 <;> simp [split,join,h]
def splitEmb:Inc↪Track⊕Flag:=⟨split,Function.LeftInverse.injective join_split⟩
def plain (q:(Track→SU2)×Seed):Fresh.Bank:=Infinite.merge q ∘ split
theorem plain_law:MeasurePreserving plain ((edgeLaw Track).prod NZLaw) Fresh.P:=(Cubic.reindex splitEmb).comp (Infinite.merge_law Track Flag)
def rot (u:Track→SU2) (z:Seed) (i:Flag):SU2:=u i.1*z i
theorem rot_law (u:Track→SU2):MeasurePreserving (rot u) NZLaw NZLaw:=by
  let p (i:Flag):MeasurePreserving (fun x:SU2=>u i.1*x) H H:=measurePreserving_mul_left H _
  refine ⟨measurable_pi_iff.mpr (fun i=>(p i).measurable.comp (measurable_pi_apply i)),?_⟩
  unfold NZLaw edgeLaw rot;rw [infinitePi_map_pi (fun _:Flag=>H) (fun i=>(p i).measurable)];simp_rw [(p _).map_eq]
def skew (q:(Track→SU2)×Seed): (Track→SU2)×Seed:=(q.1,rot q.1 q.2)
theorem skew_law:MeasurePreserving skew ((edgeLaw Track).prod NZLaw) ((edgeLaw Track).prod NZLaw):=
  (MeasurePreserving.id (edgeLaw Track)).skew_product (g:=rot)
    (by apply measurable_pi_iff.mpr;intro i;exact ((measurable_pi_apply i.1).comp measurable_fst).mul ((measurable_pi_apply i).comp measurable_snd))
    (Filter.Eventually.of_forall (fun u=>(rot_law u).map_eq))
def atParam (z:Seed) (c:Track) (t:ℝ):SU2:=if h:t=0 then 1 else z (c,⟨t,h⟩)
theorem at_zero (z:Seed) (c:Track):atParam z c 0=1:=by simp [atParam]
theorem at_ne (z:Seed) (c:Track) (t:Nonzero):atParam z c t=z (c,t):=by simp [atParam,t.property]
theorem plain_rot (u:Track→SU2) (z:Seed) (c:Track) (t:ℝ):plain (skew (u,z)) (c,t)=u c*atParam z c t:=by
  by_cases h:t=0 <;> simp [plain,skew,rot,Infinite.merge,split,atParam,h]
def conn (z:Seed) (e:Edge):SU2:=(atParam z (track e) (initial e))⁻¹*atParam z (track e) (terminal e)
theorem endpoint_meas (c:Track) (t:ℝ):Measurable (fun z:Seed=>atParam z c t):=by
  by_cases h:t=0
  · subst t;simpa only [at_zero] using (measurable_const:Measurable (fun _:Seed=>(1:SU2)))
  · simp only [atParam,dite_eq_right h];exact measurable_pi_apply _
theorem conn_meas:Measurable conn:=measurable_pi_iff.mpr (fun e=>(endpoint_meas _ _).inv.mul (endpoint_meas _ _))
theorem cancellation (q:(Track→SU2)×Seed):observe (plain (skew q))=conn q.2:=by
  rcases q with ⟨u,z⟩;funext e;change (plain _ (_, _))⁻¹*plain _ (_,_)=_
  simp only [plain_rot,conn,mul_inv_rev];group
theorem conn_law:MeasurePreserving conn NZLaw Curved.law:=by
  let p:MeasurePreserving (Prod.snd:(Track→SU2)×Seed→Seed) ((edgeLaw Track).prod NZLaw) NZLaw:=measurePreserving_snd
  have h:=observe_law.comp (plain_law.comp skew_law)
  exact ⟨conn_meas,by rw [←p.map_eq,Measure.map_map conn_meas p.measurable];exact (congrArg (fun f:((Track→SU2)×Seed)→(Edge→SU2)=>Measure.map f ((edgeLaw Track).prod NZLaw)) (funext (fun q=>(cancellation q).symm))).trans h.map_eq⟩
#print axioms rot_law
#print axioms conn_law
end LQG.Kinematics.Graph.Curved.Atlas.Pin

