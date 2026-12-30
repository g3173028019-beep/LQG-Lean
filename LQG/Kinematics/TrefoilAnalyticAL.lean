import LQG.Kinematics.GlobalImplicitKnotAtlas
import LQG.Kinematics.TrefoilAmbientInversion
import LQG.Kinematics.ClosedAnalyticCircleHaar
import Mathlib.Algebra.Ring.GrindInstances
/-! Interoperability with the actual real analytic spatial category and
the original single-carrier matrix SU(2) AL law. The knots are observed
via angular lifts of the verified embedded circular phase, not by regarding
the same projected endpoint as defining a unique path. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.ImplicitKnot.TrefoilAL
open MeasureTheory Set Trefoil
set_option backward.isDefEq.respectTransparency false
local notation "l₀" => (3*(5:ℝ)⁻¹)
local notation "r₀" => (4*(5:ℝ)⁻¹)
def vec (q:Space ℝ):PL.Point:=![q.1,q.2.1,q.2.2]
def triple (p:PL.Point):Space ℝ:=(p 0,p 1,p 2)
theorem left_vec (q:Space ℝ):triple (vec q)=q:=rfl
theorem right_vec (p:PL.Point):vec (triple p)=p:=by funext i;fin_cases i <;> rfl
theorem vec_inj:Function.Injective vec:=fun _ _ e=>congrArg triple e
def trig (s:ℝ):Phase ℝ:=⟨⟨Real.cos s,Real.sin s⟩,by simpa [Z.norm,pow_two] using Real.cos_sq_add_sin_sq s⟩
theorem add (s t:ℝ):trig (s+t)=trig s*trig t:=by
  apply Subtype.ext;change (⟨Real.cos (s+t),Real.sin (s+t)⟩:Z ℝ)=(trig s).val.mul (trig t).val
  apply Z.ext <;> simp [trig,Z.mul,Real.cos_add,Real.sin_add] <;> ring
theorem twice_trig (s:ℝ):square (trig s)=trig (2*s):=by
  change trig s*trig s=trig (2*s);rw [←add];congr 1;ring
theorem thrice_trig (s:ℝ):cube (trig s)=trig (3*s):=by
  change trig s*trig s*trig s=trig (3*s);rw [←add,←add];congr 1;ring
theorem full_phase (q:Phase ℝ):∃s∈Icc (-Real.pi) Real.pi,trig s=q:=by
  let z:ℂ:=⟨q.val.re,q.val.im⟩
  have eq:‖z‖^2=1:=by simpa [z,Complex.sq_norm,Complex.normSq_apply,Z.norm,pow_two] using q.property
  have n:‖z‖=1:=by nlinarith [norm_nonneg z]
  have ne:z≠0:=by intro e;simpa [e] using n
  refine ⟨z.arg,⟨(Complex.neg_pi_lt_arg z).le,Complex.arg_le_pi _⟩,Subtype.ext (Z.ext ?_ ?_)⟩
  · change Real.cos z.arg=z.re;simp [Complex.cos_arg ne,n]
  · change Real.sin z.arg=z.im;simp [Complex.sin_arg ne,n]
def run (s:ℝ):PL.Point:=vec (knot l₀ r₀ (trig s))
def eqn (p:PL.Point):ℝ:=cut l₀ r₀ (triple p)
theorem expr (s:ℝ):run s=![ (1-r₀*Real.sin (2*s))⁻¹*(l₀*Real.cos (3*s)),
      (1-r₀*Real.sin (2*s))⁻¹*(l₀*Real.sin (3*s)), (1-r₀*Real.sin (2*s))⁻¹*(r₀*Real.cos (2*s)) ]:=by
  dsimp only [run,knot,project,lift,vec,Z.scale];rw [twice_trig,thrice_trig];rfl
theorem analytic_run:AnalyticOnNhd ℝ run univ:=by
  rw [show run=(fun s=>![ (1-r₀*Real.sin (2*s))⁻¹*(l₀*Real.cos (3*s)),
      (1-r₀*Real.sin (2*s))⁻¹*(l₀*Real.sin (3*s)), (1-r₀*Real.sin (2*s))⁻¹*(r₀*Real.cos (2*s)) ]) from funext expr]
  intro p _
  have nz:1-r₀*Real.sin (2*p)≠0:=by nlinarith [Real.sin_le_one (2*p)]
  apply analyticAt_pi_iff.mpr;intro i;fin_cases i <;> dsimp <;> fun_prop (disch:=assumption)
theorem analytic_cut:AnalyticOnNhd ℝ eqn univ:=by
  intro p _
  have coord (i:Fin 3):AnalyticAt ℝ (fun q:PL.Point=>q i) p:=
    (LinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℝ) i).toContinuousLinearMap.analyticAt p
  have nz:1+(p 0*p 0+p 1*p 1+p 2*p 2)≠0:=ne_of_gt (positive_den (triple p))
  dsimp [eqn,cut,decode,unproject,den,spatialNorm,znum,wnum,triple,Z.scale,Z.mul,Z.norm]
  fun_prop (disch:=first | assumption | norm_num)
def window:Set ℝ:=Icc (-Real.pi) Real.pi
theorem cover:run '' window={p|eqn p=0}:=by
  ext p;constructor
  · rintro ⟨s,_,rfl⟩;change cut l₀ r₀ (knot l₀ r₀ (trig s))=0
    exact (cut_iff ..).mpr ((exact_support standard _).mpr ⟨_,rfl⟩)
  · intro hp
    obtain ⟨t,eq⟩:=(exact_support standard _).mp ((cut_iff ..).mp hp)
    obtain ⟨s,hs,e⟩:=full_phase t
    exact ⟨s,hs,by unfold run;rw [e,eq,right_vec]⟩
def model:Model where
  run:=run
  cut:=eqn
  analytic_run:=analytic_run
  analytic_cut:=analytic_cut
  window:=window
  compact_window:=isCompact_Icc
  full:=cover
  lies t:=(cut_iff ..).mpr ((exact_support standard _).mpr ⟨trig t,rfl⟩)
  infinite:=by
    let injection (s:ℝ):PL.Point:=vec (knot l₀ r₀ (base s))
    have inj:Function.Injective injection:=fun _ _ e=>base_inj (embedded standard (vec_inj e))
    apply (infinite_range_of_injective inj).mono
    rintro p ⟨s,rfl⟩;rw [cover]
    exact (cut_iff ..).mpr ((exact_support standard _).mpr ⟨base s,rfl⟩)
theorem mixed_graph {B:Model} (ne:support model≠support B):(support model∩support B).Finite:=finite_intersection ne

/-- One full orbit corresponds to the complete physical trefoil once,
not to a triple cover. The spatial half-turn sends s to 1/4 - s. -/
def siteAt (s:ℝ):PL.Point:=run (s*(2*Real.pi))
theorem periodic_site (s:ℝ) (n:ℤ):siteAt (s+n)=siteAt s:=by
  unfold siteAt run;congr 2
  apply Subtype.ext;apply Z.ext <;> simp [trig,add_mul,Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi]
theorem opposite (s:ℝ):siteAt (1/4-s)=vec (flipSpatial (triple (siteAt s))):=by
  have ang:(1/4-s)*(2*Real.pi)=Real.pi/2-s*(2*Real.pi):=by ring
  have e:trig ((1/4-s)*(2*Real.pi))=reversed (trig (s*(2*Real.pi))):=by
    rw [ang];apply Subtype.ext;apply Z.ext <;> simp [trig,reversed,Real.cos_sub,Real.sin_sub]
  unfold siteAt run;rw [e,actual_reversal];rfl
def onKnot (w:ClosedCircle.Sample) (s t:ℝ):SU2:=ClosedCircle.transport w s t
theorem angular_gauge (v:PL.Point→SU2) (w:ClosedCircle.Sample) (s t:ℝ):
    onKnot (ClosedCircle.rotateFrame (fun x=>v (siteAt x.val)) w) s t=
      v (siteAt s)*onKnot w s t*(v (siteAt t))⁻¹:=by
  have cf (a:ℝ):siteAt (ClosedCircle.phase a).val=siteAt a:=by
    change siteAt (Int.fract a)=siteAt a
    rw [←periodic_site (Int.fract a) ⌊a⌋,Int.fract_add_floor]
  simpa [onKnot,cf] using ClosedCircle.gauge (fun x=>v (siteAt x.val)) w s t
theorem one_lap (s:ℝ):MeasurePreserving (fun w:ClosedCircle.Sample=>onKnot w s (s+1)) ClosedCircle.law H:=
  ClosedCircle.once_haar s
#print axioms mixed_graph
#print axioms opposite
#print axioms angular_gauge
#print axioms one_lap
end LQG.Kinematics.Graph.AnalyticLines.ImplicitKnot.TrefoilAL
