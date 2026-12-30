import LQG.Kinematics.FiniteAnalyticPunctures
import LQG.Kinematics.GeneralSurfaceFlows
import LQG.Kinematics.PunctureFourier
/-! Fourier projectors at the actual finite set of analytic surface
contacts. Even if the spatial frequencies are incommensurate, each
finite graph samples a finite torus, and a Fourier component evolves
with the sum of its local half-integer weighted frequencies. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.GeneralSurface.Quanta
open PL MeasureTheory SpinAxis UnitAddTorus
open scoped InnerProductSpace
open PL.Surface.Joint (localField torus_zero torus_cont torus_add rate weight phase_rate characters_add characters_inv torusCurve_real)
open PL.Surface.Charge (period)
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
local instance : MeasureSpace UnitAddCircle:=⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume:Measure UnitAddCircle):=inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
def reads (S:Level) (P:Finset Point) (v:Hilbert):Prop:=∀h k:Point→SU2,Set.EqOn h k P→U S h v=U S k v
def act (S:Level) (d:Point→Direction) (P:Finset Point) (z:UnitAddTorus P):=U S (localField d P z)
theorem act_zero (S:Level) (d:Point→Direction) (P:Finset Point) (u:Hilbert):act S d P 0 u=u:=by
  have eq:localField d P 0=fun _=>1:=by funext x;simp [localField,torus_zero]
  rw [act,eq,U_one]
theorem act_cont (S:Level) (d:Point→Direction) (P:Finset Point) (u:Hilbert):Continuous (fun z:UnitAddTorus P=>act S d P z u):=by
  apply (Profile.strong S u).comp;apply continuous_pi;intro x
  by_cases on:x∈P
  · simp only [localField,dif_pos on];exact (torus_cont (d x)).comp (continuous_apply _)
  · simp only [localField,dif_neg on];exact continuous_const
theorem advance (S:Level) (d:Point→Direction) (w:Point→ℝ) (P:Finset Point) (u:Hilbert) (a:reads S P u) (t:ℝ) (z:UnitAddTorus P):
    flow S d w t (act S d P z u)=act S d P (z+rate w P t) u:=by
  rw [flow,act,U_mul];apply a;intro p hp;change p∈P at hp
  simp only [localField,dif_pos hp,Pi.add_apply,torus_add,rate,torusCurve_real]
  congr 2;field_simp [show period≠0 by exact ne_of_gt (Fact.out:0<period)]
def component (S:Level) (d:Point→Direction) (P:Finset Point) (m:P→ℤ) (u:Hilbert):=mFourierCoeff (fun z:UnitAddTorus P=>act S d P z u) m
theorem evolves (S:Level) (d:Point→Direction) (w:Point→ℝ) (P:Finset Point) (m:P→ℤ) (u:Hilbert) (a:reads S P u) (t:ℝ):
    flow S d w t (component S d P m u)=LQG.Kinematics.Graph.Flux.oscillator (weight w P m) t • component S d P m u:=by
  let F (z:UnitAddTorus P):=mFourier (-m) z • act S d P z u
  change flow S d w t (∫z,F z)=LQG.Kinematics.Graph.Flux.oscillator (weight w P m) t • ∫z,F z
  rw [←(flow S d w t).integral_comp_comm,←phase_rate w P m t]
  have twist (z:UnitAddTorus P):flow S d w t (F z)=mFourier m (rate w P t) • F (rate w P t+z):=by
    simp only [F,map_smul,advance S d w P u a,characters_add,smul_smul,←mul_assoc,characters_inv,one_mul]
    rw [add_comm]
  simp only [twist,integral_smul];rw [integral_add_left_eq_self]
/-- Detection is an abstract fact about a continuous vector-valued torus
orbit; no completeness of continuum graph modes is postulated here. -/
theorem detects_value {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (P:Finset Point) (F:C(UnitAddTorus P,V)) (z:V) (van:∀m:P→ℤ,inner ℂ z (mFourierCoeff F m)=0):inner ℂ z (F 0)=0:=by
  let f:C(UnitAddTorus P,ℂ):=⟨fun θ=>inner ℂ z (F θ),continuous_const.inner F.continuous⟩
  have coeff (m:P→ℤ):mFourierCoeff f m=0:=by
    let Z:=innerSL ℂ z
    have hi:Integrable (fun θ:UnitAddTorus P=>mFourier (-m) θ • F θ) volume:=
      ((mFourier (-m)).continuous.smul F.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have eq:=Z.integral_comp_comm hi
    change (∫θ:UnitAddTorus P,inner ℂ z (mFourier (-m) θ • F θ))=inner ℂ z (mFourierCoeff F m) at eq
    simp only [inner_smul_right,van m] at eq;exact eq
  let f₂:=ContinuousMap.toLp 2 volume ℂ f
  have co:mFourierBasis.repr f₂=0:=by
    ext m;change mFourierBasis.repr f₂ m=0;rw [mFourierBasis_repr,mFourierCoeff_toLp,coeff]
  have zero:=mFourierBasis.repr.injective (co.trans (map_zero _).symm)
  have func:f=0:=(ContinuousMap.toLp_injective (p:=2) (𝕜:=ℂ) volume) (zero.trans (map_zero _).symm)
  exact congrArg (fun q:C(UnitAddTorus P,ℂ)=>q 0) func
theorem detect (S:Level) (d:Point→Direction) (P:Finset Point) (z u:Hilbert)
    (a:∀m:P→ℤ,inner ℂ z (component S d P m u)=0):inner ℂ z u=0:=by
  let F:C(UnitAddTorus P,Hilbert):=⟨fun θ=>act S d P θ u,act_cont S d P u⟩
  have r:=detects_value P F z a;change inner ℂ z (act S d P 0 u)=0 at r;rwa [act_zero] at r
#print axioms evolves
#print axioms detect
end LQG.Kinematics.Graph.Curved.GeneralSurface.Quanta
