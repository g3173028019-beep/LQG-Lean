import LQG.Kinematics.FluxPlaneCut
/-! A plane-hinge PL transformation: one closed half-space is unchanged,
the other follows an affine equivalence which fixes the cutting plane
pointwise and preserves its defining height. A naive relabelling of
straight segments misses kinked paths. The frame change is a genuine
measure-preserving sewing anchored at the intersections. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Hinge
open MeasureTheory MeasureTheory.Measure Surface
open LQG.Kinematics.Graph.Infinite (edgeLaw)
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

structure Bend (n:Plane) where
  motion : Point ≃ᵃ[ℝ] Point
  height : ∀x,n (motion x)=n x
  fixed : ∀x,n x=0→motion x=x

namespace Bend
variable {n:Plane} (B:Bend n)
def side (n:Plane) (i:Flag) := 0<n i.2
def relabel (i:Flag) := if side n i then flagMap B.motion i else i
theorem relabel_inj : Function.Injective B.relabel := by
  intro i j e
  have h (k:Flag) : n (B.relabel k).2=n k.2 := by
    by_cases hk:side n k <;> simp [relabel,hk,flagMap,B.height]
  have hgt : side n i ↔ side n j := by
    have eq := (h i).symm.trans ((congrArg (fun k:Flag=>n k.2) e).trans (h j))
    simp [side,eq]
  by_cases hi:side n i
  · apply flag_inj B.motion; simpa [relabel,hi,hgt.mp hi] using e
  · simpa [relabel,hi,not_congr hgt |>.mp hi] using e

def rewired (a:Frames) := a ∘ B.relabel
theorem rewired_haar : MeasurePreserving B.rewired (edgeLaw Flag) (edgeLaw Flag) :=
  Cubic.reindex ⟨B.relabel,B.relabel_inj⟩

def correction (b:Frames) (i:Flag) : SU2 :=
  if Cuts n i.1 then b (i.1,pin n i.1)*(b (i.1.map B.motion.toAffineMap,pin n i.1))⁻¹ else 1
theorem correction_meas (i:Flag) : Measurable (fun a=>B.correction a i) := by
  by_cases c:Cuts n i.1 <;> simp only [correction,c,ite_true,ite_false] <;> fun_prop
theorem correction_pinned (a c:Frames) (i:Flag) :
    B.correction (mix (side n) (a,c)) i=B.correction a i := by
  by_cases h:Cuts n i.1
  · simp [correction,h,mix,side,(pin_spec h).2]
  · simp [correction,h]

def sew (a:Frames) (i:Flag) := if side n i then B.correction a i*a i else a i
theorem sew_haar : MeasurePreserving B.sew (edgeLaw Flag) (edgeLaw Flag) := by
  let move (b c:Frames) (i:Flag) := B.correction b i*c i
  have fiber (b:Frames) : MeasurePreserving (move b) (edgeLaw Flag) (edgeLaw Flag) := by
    have hi (i:Flag) : MeasurePreserving (fun q:SU2=>B.correction b i*q) H H := measurePreserving_mul_left H _
    refine ⟨measurable_pi_iff.mpr (fun i=>(hi i).measurable.comp (measurable_pi_apply i)),?_⟩
    change (edgeLaw Flag).map (fun c i=>B.correction b i*c i)=_
    rw [infinitePi_map_pi (fun _:Flag=>H) (fun i=>(hi i).measurable)]; simp_rw [(hi _).map_eq]
  let lift (z:Frames×Frames) := (z.1,move z.1 z.2)
  have ml : MeasurePreserving lift ((edgeLaw Flag).prod (edgeLaw Flag)) ((edgeLaw Flag).prod (edgeLaw Flag)) := by
    apply (MeasurePreserving.id (edgeLaw Flag)).skew_product (g:=move)
    · apply measurable_pi_iff.mpr; intro i
      exact ((B.correction_meas i).comp measurable_fst).mul ((measurable_pi_apply i).comp measurable_snd)
    · exact Filter.Eventually.of_forall (fun b=>(fiber b).map_eq)
  have eq : B.sew ∘ mix (side n)=mix (side n) ∘ lift := by
    funext z i; by_cases h:side n i
    · change (if _ then _ else _) = (if _ then _ else _)
      simp [sew,mix,lift,move,h,B.correction_pinned]
    · simp [sew,mix,lift,h]
  have m : Measurable B.sew := by
    apply measurable_pi_iff.mpr; intro i; by_cases h:side n i
    · simp only [sew,ite_eq_left h]; exact (B.correction_meas i).mul (measurable_pi_apply i)
    · simp only [sew,ite_eq_right h]; exact measurable_pi_apply i
  refine ⟨m,?_⟩
  conv_lhs => rw [←(mix_haar (side n)).map_eq]
  rw [Measure.map_map m (mix_haar (side n)).measurable,eq,←Measure.map_map (mix_haar (side n)).measurable ml.measurable,
    ml.map_eq,(mix_haar (side n)).map_eq]

def frameAction (a:Frames) := B.sew (B.rewired a)
theorem frames_haar : MeasurePreserving B.frameAction (edgeLaw Flag) (edgeLaw Flag) := B.sew_haar.comp B.rewired_haar

#print axioms frames_haar
end Bend
end LQG.Kinematics.Graph.PL.Hinge
