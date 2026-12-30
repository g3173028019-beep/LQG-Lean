import LQG.Kinematics.CurvedAnalyticFlux
/-! Joint continuity of the action in its rotation parameter and in
the product topology on configurations, by finiteness of local contact lists. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Flux
open MeasureTheory PL
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 75000
abbrev PathC:=Edge→SU2
variable (h:ℝ→Point→SU2) (hc:∀p,Continuous fun t=>h t p)
include hc
theorem pulse_cont (S:Level) (p:ℝ):Continuous (fun z:ℝ×PathC=>pulse S p (h z.1) z.2):=by
  apply continuous_pi;rintro (e|⟨c,s,t⟩)
  · exact (continuous_apply (.inl e:Edge)).comp continuous_snd
  · have ev (x:Edge):Continuous (fun z:ℝ×PathC=>z.2 x):=(continuous_apply x).comp continuous_snd
    have g:Continuous (fun z:ℝ×PathC=>h z.1 (aSite c p)):=(hc _).comp continuous_fst
    by_cases l:active S p (c,s) <;> by_cases r:active S p (c,t) <;> simp only [pulse,l,r,ite_true,ite_false,insertAt] <;>
      skip
    · exact ev (arc c s t)
    · exact ((ev (arc c s p)).mul g.inv).mul (ev (arc c p t))
    · exact ((ev (arc c s p)).mul g).mul (ev (arc c p t))
    · exact ev (arc c s t)
theorem batch_cont (S:Level) (ps:List ℝ):Continuous (fun z:ℝ×PathC=>batch S (h z.1) ps z.2):=by
  induction ps with
  | nil=>exact continuous_snd
  | cons p ps ih=>exact (pulse_cont h hc S p).comp (continuous_fst.prodMk ih)
theorem all_cont (S:Level):Continuous (fun z:ℝ×PathC=>all S (h z.1) z.2):=by
  apply continuous_pi;rintro (e|q)
  · exact (continuous_apply (.inl e:Edge)).comp continuous_snd
  · exact (continuous_apply (.inr q:Edge)).comp (batch_cont h hc S (contacts S q).sort)
theorem old_cont (n:Surface.Plane):Continuous (fun z:ℝ×PathC=>supportOld n (h z.1) z.2):=by
  apply continuous_pi;rintro (⟨s,t⟩|q)
  · have ev (e:Segment):Continuous (fun z:ℝ×PathC=>z.2 (.inl e)):=(continuous_apply (.inl e:Edge)).comp continuous_snd
    have g:Continuous (fun z:ℝ×PathC=>h z.1 (Surface.hit n s t)):=(hc _).comp continuous_fst
    by_cases l:0<n s <;> by_cases r:0<n t <;> simp only [supportOld,Surface.rotate,l,r,ite_true,ite_false,Surface.insert,straightPart] <;>
      skip
    · exact ev (s,t)
    · exact ((ev (s,Surface.hit n s t)).mul g.inv).mul (ev (Surface.hit n s t,t))
    · exact ((ev (s,Surface.hit n s t)).mul g).mul (ev (Surface.hit n s t,t))
    · exact ev (s,t)
  · exact (continuous_apply (.inr q:Edge)).comp continuous_snd
theorem plane_cont (n:Surface.Plane):Continuous (fun z:ℝ×PathC=>plane n (h z.1) z.2):=
  (old_cont h hc n).comp (continuous_fst.prodMk (all_cont h hc (levelOfPlane n)))
#print axioms plane_cont
end LQG.Kinematics.Graph.Curved.Flux
