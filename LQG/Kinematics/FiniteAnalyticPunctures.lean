import LQG.Kinematics.AllProfileTopology
import LQG.Kinematics.AnalyticArcNaturality
/-! Each finite mixed graph samples a true, finite spatial set from an
arbitrary analytic surface and no other profile values. This remains
true for arbitrary cylinder L² data, not only smooth observables. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.GeneralSurface.Profile
open PL MeasureTheory SpinChart Finset Set
attribute [local instance] Classical.decEq
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
private theorem pulse_specific (S:Level) (c:AnalyticCurve) (p:ℝ) {h k:Fields} {a b:Config}
    (v:h (aSite c p)=k (aSite c p)) (B:Flux.SameCarrier c c a b):Flux.SameCarrier c c (Flux.pulse S p h a) (Flux.pulse S p k b):=by
  intro s t;have E (u v:ℝ):a (.inr (c,u,v))=b (.inr (c,u,v)):=B u v
  by_cases l:Flux.active S p (c,s) <;> by_cases r:Flux.active S p (c,t) <;> simp only [arc,Flux.pulse,l,r,ite_true,ite_false,Flux.insertAt,E,v]
private theorem finite_curve (S:Level) (c:AnalyticCurve) (P:List ℝ) {h k:Fields} (H:∀p∈P,h (aSite c p)=k (aSite c p)) (a:Config):
    Flux.SameCarrier c c (Flux.batch S h P a) (Flux.batch S k P a):=by
  induction P with
  | nil=>intro s t;rfl
  | cons p ps ih=>exact pulse_specific S c p (H p List.mem_cons_self) (ih (fun q m=>H q (List.mem_cons_of_mem _ m)))
def arcHits (S:Level) (q:Request):Finset Point:=(contacts S q).image (aSite q.1)
theorem arc_local (S:Level) (q:Request) {h k:Fields} (v:Set.EqOn h k (arcHits S q)) (a:Config):
    Flux.all S h a (.inr q)=Flux.all S k a (.inr q):=by
  let P:=(contacts S q).sort (·≤·)
  have m (p:ℝ) (hp:p∈P):h (aSite q.1 p)=k (aSite q.1 p):=v (mem_image_of_mem _ ((mem_sort _).mp hp))
  exact finite_curve S q.1 P m a _ _
def lineHits (S:Level) (e:Segment):Finset Point:=
  if eq:e.1=e.2 then ∅ else
    let D:=lineChart e eq
    (arcHits (virtualLevel D S) (request D e)).image (fun p=>D.embed (p 0))
def hits (S:Level):Edge→Finset Point
  | .inl e=>lineHits S e
  | .inr q=>arcHits S q
theorem local_field (S:Level) (e:Edge) {h k:Fields} (H:Set.EqOn h k (hits S e)) (a:Config):surface S h a e=surface S k a e:=by
  rcases e with e|q
  · by_cases eq:e.1=e.2
    · change rotate S h (straightPart a) e=rotate S k (straightPart a) e;simp only [rotate,dif_pos eq]
    · let D:=lineChart e eq
      have v:Set.EqOn (profile D h) (profile D k) (arcHits (virtualLevel D S) (request D e)):=by
        intro p hp;apply H;change D.embed (p 0)∈lineHits S e;simp only [lineHits,dif_neg eq];exact mem_image_of_mem _ hp
      change rotate S h (straightPart a) e=rotate S k (straightPart a) e
      simp only [rotate,dif_neg eq];exact arc_local (virtualLevel D S) (request D e) v (virtual D (straightPart a))
  · exact arc_local S q H a
def punctures (S:Level) (B:Finset Edge):Finset Point:=Finset.univ.biUnion (fun i:Idx B=>hits S (edge B i))
theorem flat_local (S:Level) (B:Finset Edge) {h k:Fields} (p:Set.EqOn h k (punctures S B)) (a:Config):
    flat B (surface S h a)=flat B (surface S k a):=by
  funext i;exact local_field S (edge B i) (fun x hx=>p (mem_biUnion.mpr ⟨i,mem_univ _,hx⟩)) a
theorem chart_local (S:Level) (B:Finset Edge) {h k:Fields} (p:Set.EqOn h k (punctures S B)) (u:Space (Idx B)):
    U S h (pull B u)=U S k (pull B u):=by
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ u)=Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ u)
  simp only [←Lp.compMeasurePreserving_comp_apply];apply same;exact funext (flat_local S B p)
where
  same {f g:Config→Idx B→SU2} (m:MeasurePreserving f Curved.law (graphHaar (Idx B))) (n:MeasurePreserving g Curved.law (graphHaar _)) (u:Space (Idx B)) (eq:f=g):
      Lp.compMeasurePreserving _ m u=Lp.compMeasurePreserving _ n u:=by subst g;rfl
#print axioms local_field
#print axioms chart_local
end LQG.Kinematics.Graph.Curved.GeneralSurface.Profile
