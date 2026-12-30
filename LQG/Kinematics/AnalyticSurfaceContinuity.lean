import LQG.Kinematics.GeneralAnalyticSurface
import LQG.Kinematics.CurvedFluxParametric
/-! Joint continuity in the configuration and a parameter-dependent point
profile, on both types of path. No spatial continuity of the profile is
required. Finitely many local intersections suffice even for surfaces
meeting a noncompact support infinitely often. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.GeneralSurface
open PL
open Flux (PathC)
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
variable (h:ℝ→Point→SU2) (hc:∀p,Continuous fun t=>h t p)
include hc
theorem old_cont (S:Level):Continuous (fun z:ℝ×PathC=>onlyOld S (h z.1) z.2):=by
  apply continuous_pi;rintro (e|q)
  · by_cases eq:e.1=e.2
    · simp only [onlyOld,rotate,dif_pos eq,straightPart];exact (continuous_apply (.inl e:Edge)).comp continuous_snd
    · let D:=lineChart e eq
      have v:Continuous (fun z:ℝ×PathC=>virtual D (straightPart z.2)):=by
        apply continuous_pi;rintro (b|⟨c,s,t⟩)
        · exact continuous_const
        · exact (continuous_apply (.inl (D.embed s,D.embed t):Edge)).comp continuous_snd
      have cc (p:Point):Continuous (fun t=>profile D (h t) p):=hc _
      have all:=Flux.all_cont (fun t=>profile D (h t)) cc (virtualLevel D S)
      have eval:Continuous (fun b:PathC=>b (.inr (request D e))) := continuous_apply _
      have composed:=eval.comp (all.comp (continuous_fst.prodMk v))
      simp only [onlyOld,rotate,dif_neg eq]
      exact composed
  · exact (continuous_apply (.inr q:Edge)).comp continuous_snd
theorem joint_cont (S:Level):Continuous (fun z:ℝ×PathC=>surface S (h z.1) z.2):=
  (old_cont h hc S).comp (continuous_fst.prodMk (Flux.all_cont h hc S))
#print axioms joint_cont
end LQG.Kinematics.Graph.Curved.GeneralSurface
