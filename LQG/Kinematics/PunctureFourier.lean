import LQG.Kinematics.PunctureTorus
/-! Vector-valued joint Fourier projectors of the finite-puncture torus,
and detection of every vector by these characters. This treats irrational
relative amplitudes without imposing a period on the one-parameter flow. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface.Joint
open MeasureTheory SpinAxis Spatial UnitAddTorus
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume:Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem characters_add {I:Type*} [Fintype I] (m:I→ℤ) (z w:UnitAddTorus I) :
    mFourier m (z+w)=mFourier m z*mFourier m w := by
  simp only [mFourier,ContinuousMap.coe_mk,Pi.add_apply,AddCircle.fourier_apply,zsmul_add,AddCircle.toCircle_add,Circle.coe_mul,Finset.prod_mul_distrib]
theorem characters_inv {I:Type*} [Fintype I] (m:I→ℤ) (z:UnitAddTorus I) :
    mFourier m z*mFourier (-m) z=1 := by
  rw [←mFourier_add,add_neg_cancel,mFourier_zero,ContinuousMap.one_apply]

def component (n:Plane) (d:Point→Direction) (S:Finset Point) (m:S→ℤ) (v:GlobalH) :=
  mFourierCoeff (fun z:UnitAddTorus S=>action n d S z v) m
theorem component_evolves (n:Plane) (d:Point→Direction) (a:Point→ℝ) (S:Finset Point) (m:S→ℤ) (v:GlobalH)
    (hv:sees n S v) (t:ℝ) :
    weighted n d a t (component n d S m v)=Flux.oscillator (weight a S m) t • component n d S m v := by
  let F (z:UnitAddTorus S):=mFourier (-m) z • action n d S z v
  change weighted n d a t (∫z,F z)=Flux.oscillator (weight a S m) t • ∫z,F z
  rw [←(weighted n d a t).integral_comp_comm,←phase_rate a S m t]
  have twist (z:UnitAddTorus S) : weighted n d a t (F z)=mFourier m (rate a S t) • F (rate a S t + z) := by
    simp only [F,map_smul,advance n d a S v hv,characters_add,smul_smul,←mul_assoc,characters_inv,one_mul]
    rw [add_comm]
  simp only [twist,integral_smul]
  rw [integral_add_left_eq_self]

theorem fourier_detect (n:Plane) (d:Point→Direction) (S:Finset Point) (z v:GlobalH)
    (h:∀m:S→ℤ,inner ℂ z (component n d S m v)=0) : inner ℂ z v=0 := by
  let f:C(UnitAddTorus S,ℂ):=⟨fun θ=>inner ℂ z (action n d S θ v),continuous_const.inner (orbit_cont n d S v)⟩
  have hc (m:S→ℤ) : mFourierCoeff f m=0 := by
    let Z:=innerSL ℂ z
    have integrable:Integrable (fun θ:UnitAddTorus S=>mFourier (-m) θ • action n d S θ v) volume :=
      ((mFourier (-m)).continuous.smul (orbit_cont n d S v)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have eq:=Z.integral_comp_comm integrable
    change (∫θ:UnitAddTorus S,inner ℂ z (mFourier (-m) θ • action n d S θ v))=inner ℂ z (component n d S m v) at eq
    simp only [inner_smul_right,h m] at eq
    exact eq
  let f₂:=ContinuousMap.toLp 2 volume ℂ f
  have co : mFourierBasis.repr f₂=0 := by
    ext m;change mFourierBasis.repr f₂ m=0;rw [mFourierBasis_repr,mFourierCoeff_toLp,hc]
  have zero:=mFourierBasis.repr.injective (co.trans (map_zero _).symm)
  have func : f=0 :=(ContinuousMap.toLp_injective (p:=2) (𝕜:=ℂ) volume) (zero.trans (map_zero _).symm)
  have f0:=congrArg (fun q:C(UnitAddTorus S,ℂ)=>q 0) func
  change inner ℂ z (action n d S 0 v)=0 at f0;rwa [action_zero] at f0

#print axioms component_evolves
#print axioms fourier_detect
end LQG.Kinematics.Graph.PL.Surface.Joint
