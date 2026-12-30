import LQG.Kinematics.PointwiseWeyl
import LQG.Kinematics.SurfaceChargeCircle
import LQG.Kinematics.FluxCartan
import LQG.Kinematics.SmoothFluxSampling
import Mathlib.Analysis.Fourier.AddCircleMulti
/-! Independent compact angular variables at the actual finite set of
spatial punctures. A general real smearing restricts to a possibly
irrational straight flow on this torus, not necessarily to a closed circle. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface.Joint
open MeasureTheory SpinAxis Charge Spatial
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false

theorem full_turn (d:Direction) : curve d period=1 := by
  rw [show period=2*Real.pi+2*Real.pi by unfold period;ring,curve_add,twoPi,centre_sq]
def one_period (d:Direction) : Function.Periodic (fun s:ℝ=>curve d (period*s)) 1 := by
  intro s;change curve d (period*(s+1))=curve d (period*s);rw [mul_add,mul_one,curve_add,full_turn,mul_one]
def torusCurve (d:Direction) (t:UnitAddCircle) := (one_period d).lift t
@[simp] theorem torusCurve_real (d:Direction) (s:ℝ) : torusCurve d (s:UnitAddCircle)=curve d (period*s) := rfl
theorem torus_cont (d:Direction) : Continuous (torusCurve d) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr;exact (curve_cont d).comp (continuous_const.mul continuous_id)
theorem torus_add (d:Direction) (s t:UnitAddCircle) : torusCurve d (s+t)=torusCurve d s*torusCurve d t := by
  induction s using QuotientAddGroup.induction_on with
  | H s => induction t using QuotientAddGroup.induction_on with
    | H t => change curve d (period*(s+t))=curve d (period*s)*curve d (period*t);rw [mul_add,curve_add]
theorem torus_zero (d:Direction) : torusCurve d 0=1 := by
  change curve d (period*(0:ℝ))=1;rw [mul_zero,curve_zero]
def localField (d:Point→Direction) (S:Finset Point) (z:UnitAddTorus S) (p:Point) :=
  if hp:p∈S then torusCurve (d p) (z ⟨p,hp⟩) else 1
def action (n:Plane) (d:Point→Direction) (S:Finset Point) (z:UnitAddTorus S) := U n (localField d S z)
theorem action_zero (n:Plane) (d:Point→Direction) (S:Finset Point) (v:GlobalH) : action n d S 0 v=v := by
  have eq:localField d S 0=fun _=>1:=by funext p;simp [localField,torus_zero]
  rw [action,eq,pull_one]
theorem orbit_cont (n:Plane) (d:Point→Direction) (S:Finset Point) (v:GlobalH) :
    Continuous (fun z:UnitAddTorus S=>action n d S z v) := by
  apply (pointwise_strong n v).comp;apply continuous_pi; intro p
  by_cases hp:p∈S
  · simp only [localField,dif_pos hp];exact (torus_cont (d p)).comp (continuous_apply _)
  · simp only [localField,dif_neg hp];exact continuous_const
def rate (a:Point→ℝ) (S:Finset Point) (t:ℝ) : UnitAddTorus S :=
  fun p=>((a p.val*t/period:ℝ):UnitAddCircle)
def weight (a:Point→ℝ) (S:Finset Point) (m:S→ℤ) : ℝ := ∑ p:S,((m p:ℝ)/2)*a p
theorem phase_rate (a:Point→ℝ) (S:Finset Point) (m:S→ℤ) (t:ℝ) :
    UnitAddTorus.mFourier m (rate a S t)=Flux.oscillator (weight a S m) t := by
  unfold UnitAddTorus.mFourier rate Flux.oscillator weight;simp only [ContinuousMap.coe_mk,AddCircle.fourier_coe_apply]
  rw [←Complex.exp_sum];congr 1;push_cast;simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl;intro p _
  unfold period;push_cast;field_simp [Real.pi_ne_zero];ring

def sees (n:Plane) (S:Finset Point) (v:GlobalH) := ∀h k:Fields,(∀p∈S,h p=k p)→U n h v=U n k v
theorem advance (n:Plane) (d:Point→Direction) (a:Point→ℝ) (S:Finset Point) (v:GlobalH) (hv:sees n S v)
    (t:ℝ) (z:UnitAddTorus S) :
    weighted n d a t (action n d S z v)=action n d S (z+rate a S t) v := by
  rw [weighted,action,pull_mul];apply hv;intro p hp
  simp only [localField,dif_pos hp,Pi.add_apply,torus_add,rate,torusCurve_real]
  congr 2;field_simp [show period≠0 by exact ne_of_gt (Fact.out:0<period)]

#print axioms phase_rate
#print axioms advance
end LQG.Kinematics.Graph.PL.Surface.Joint
