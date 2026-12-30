import LQG.Continuum.HanPeriodicLattice
/-! A specific non-flat corner on the finite four-torus occurs with full Haar
measure. Its absence is not an assumption on angular KAK selections. -/
noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal
namespace LQG.Continuum.CubeStar
open LQG.SpinFoam LQG.SpinFoam.LightlikePort
theorem compact_null:haarC {G:Frame|coshDist G=1}=0:=by
  classical
  let S:Set Frame:={G|coshDist G=1}
  let f:=({1}:Set ℝ).indicator (fun _=>1:ℝ→ℝ≥0∞)
  have s:MeasurableSet S:=measurableSet_eq_fun continuous_coshDist.measurable measurable_const
  have E(G:Frame):f (coshDist G)=S.indicator 1 G:=by
    by_cases K:coshDist G=1 <;>simp [f,S,K]
  have R:=lintegral_coshDist (Φ:=f) (measurable_const.indicator (measurableSet_singleton 1))
  have Z:(∫⁻u in Ioi (1:ℝ),ENNReal.ofReal (sqrt (u^2-1))*f u)=0:=by
    calc _=∫⁻_u in Ioi (1:ℝ),(0:ℝ≥0∞):=by
             apply setLIntegral_congr_fun measurableSet_Ioi;intro u hu
             have K:u≠1:=ne_of_gt hu;simp [f,K]
         _=0:=by simp
  simp_rw [E] at R;rw [lintegral_indicator_one s,Z,mul_zero] at R;exact R
theorem noncompact_ae:∀ᵐ G:Frame ∂haarC,1<coshDist G:=by
  apply ae_iff.mpr;apply measure_mono_null _ compact_null
  intro G h;change ¬1<coshDist G at h;exact le_antisymm (le_of_not_gt h) (coshDist_at_least_one G)
theorem coordinate_ae {X I:Type*}[Fintype I][MeasurableSpace X](μ:Measure X)[SigmaFinite μ]
 (i:I)(p:X→Prop)(h:∀ᵐ G:X ∂μ,p G):
 ∀ᵐ y:I→X ∂Measure.pi (fun _:I=>μ),p (y i):=by
  have Q:=Measure.quasiMeasurePreserving_eval (α:=fun _:I=>X) (fun _:I=>μ) i
  exact Q.ae (p:=p) h
theorem a_selected_corner {V:Type*}[Fintype V][AddCommGroup V](δ:Axis→V):
 ∀ᵐ x:Field V ∂siteMeasure V, 0<Real.arcosh (coshDist (cornerFn δ 0 0 0 x)):=by
  have f:∀ᵐ y:Config ∂starHaar,1<coshDist (y 1):=
    coordinate_ae (I:=Fin 7) haarC 1 (fun G=>1<coshDist G) noncompact_ae
  have T:∀ᵐ x:Field V ∂siteMeasure V,1<coshDist (x 0 1):=
    coordinate_ae (I:=V) starHaar 0 (fun y=>1<coshDist (y 1)) f
  filter_upwards [T] with x H
  have E:cornerFn δ 0 0 0 x=(x 0 1)⁻¹:=by
    change ((x (0+0) 1)⁻¹*(1:Frame))=_;simp
  rw [E,inv_coshDist];exact Real.arcosh_pos H
#print axioms a_selected_corner
end LQG.Continuum.CubeStar
