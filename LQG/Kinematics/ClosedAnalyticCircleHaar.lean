import LQG.Kinematics.ClosedAnalyticCircleTransport
import LQG.Kinematics.IntervalTransport
/-! Exact cyclic graph marginals from a *single* random connection on a
closed spatial circle. Arc subdivision leaves the same monodromy; the last
edge is not fixed by the other edges, since the independent Haar cycle
variable supplies precisely one further degree of freedom. -/
noncomputable section
namespace LQG.Kinematics.Graph.ClosedCircle
open Set MeasureTheory MeasureTheory.Measure
set_option backward.isDefEq.respectTransparency false

def law : Measure Sample := (Interval.framesLaw Phase).prod H
instance : IsProbabilityMeasure (Interval.framesLaw Phase) := by
  unfold Interval.framesLaw;infer_instance
instance : IsProbabilityMeasure law := by unfold law;infer_instance

abbrev Cut (m : ℕ) := Fin (m+1) ↪ Phase
def links {m : ℕ} (v : Cut m) (w : Sample) : (Fin m → SU2) × SU2 :=
  (fun i=>transport w (v i.castSucc).val (v i.succ).val,
    transport w (v (Fin.last m)).val ((v 0).val+1))
theorem within (w : Sample) (x y : Phase) :
    transport w x.val y.val = (w.1 x)⁻¹ * w.1 y := by
  simp [transport,lifted,phase_on_cut,Int.floor_eq_zero_iff.mpr x.property,Int.floor_eq_zero_iff.mpr y.property]
theorem closing (w : Sample) (x y : Phase) :
    transport w x.val (y.val+1) = (w.1 x)⁻¹ * w.2 * w.1 y := by
  change transport w x.val (y.val+((1:ℤ):ℝ)) = _
  rw [transport,frame_deck,zpow_one]
  simp [lifted,phase_on_cut,Int.floor_eq_zero_iff.mpr x.property,Int.floor_eq_zero_iff.mpr y.property,mul_assoc]

/-- All k edges of any cyclically cut polygon around the circle have
independent Haar law. The endpoints in the cut are distinct, including
the single-vertex cycle at m=0. No limiting grid is needed. -/
theorem cyclic_partition {m : ℕ} (v : Cut m) :
    MeasurePreserving (links v) law ((graphHaar (Fin m)).prod H) := by
  let f (u : Phase → SU2) := fun i : Fin m => Interval.transport u (v i.castSucc) (v i.succ)
  let g (u : Phase → SU2) (M : SU2) := (u (v (Fin.last m)))⁻¹*M*u (v 0)
  have hf : MeasurePreserving f (Interval.framesLaw Phase) (graphHaar (Fin m)) := Interval.partition_haar v
  have mg : Measurable (Function.uncurry g) := by
    change Measurable (fun w : Sample => (w.1 (v (Fin.last m)))⁻¹*w.2*w.1 (v 0));fun_prop
  have hg (u : Phase → SU2) : MeasurePreserving (g u) H H :=
    (measurePreserving_mul_right H (u (v 0))).comp
      (measurePreserving_mul_left H ((u (v (Fin.last m)))⁻¹))
  have q := hf.skew_product (g:=g) mg (Filter.Eventually.of_forall fun u=>(hg u).map_eq)
  have iden : links v = fun w : Sample => (f w.1, g w.1 w.2) := by
    funext w;apply Prod.ext
    · funext i;exact within w _ _
    · exact closing w _ _
  rw [iden];exact q

/-- Once-around transport is Haar at every basepoint (in contrast to a
pure endpoint frame model, where it would be identically one). -/
theorem once_haar (s : ℝ) : MeasurePreserving (fun w : Sample => transport w s (s+1)) law H := by
  let g (u : Phase → SU2) (M : SU2) := (u (phase s))⁻¹*M*u (phase s)
  have mg : Measurable (Function.uncurry g) := by
    change Measurable (fun w : Sample => (w.1 (phase s))⁻¹*w.2*w.1 (phase s));fun_prop
  have hg (u : Phase → SU2) : MeasurePreserving (g u) H H :=
    (measurePreserving_mul_right H (u (phase s))).comp
      (measurePreserving_mul_left H ((u (phase s))⁻¹))
  have q := (MeasurePreserving.id (Interval.framesLaw Phase)).skew_product (g:=g) mg
    (Filter.Eventually.of_forall fun u=>(hg u).map_eq)
  have iden : (fun w : Sample => transport w s (s+1)) = fun w => g w.1 w.2 := by
    funext w
    change transport w s (s+((1:ℤ):ℝ)) = _
    rw [winding,zpow_one]
  rw [iden];exact measurePreserving_snd.comp q

#print axioms cyclic_partition
#print axioms once_haar
end LQG.Kinematics.Graph.ClosedCircle
