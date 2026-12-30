import LQG.Continuum.ReggeFiniteGridFocus
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/-! Physical regular lattices on the two transverse screens. The
selectors include independent offsets and choose the higher cell at
a crease. Paired ray displacements, not derivatives of this
discontinuous selector, constitute the detector. -/
noncomputable section
open Filter Set
open scoped Topology
namespace LQG.Continuum.NullBeamReal
open NullBeam NullWaveTrain
def anchor (h u x:ℝ):ℝ:=u+h*(⌊(x-u)/h⌋:ℤ)
theorem anchor_covers {h:ℝ}(hp:0<h)(u:ℝ):Covers h (anchor h u):=by
 intro x
 have lo:=(le_div_iff₀ hp).mp (Int.floor_le ((x-u)/h))
 have hi:=(div_lt_iff₀ hp).mp (Int.lt_floor_add_one ((x-u)/h))
 unfold anchor;constructor <;> nlinarith
theorem anchor_shift {h:ℝ}(hp:0<h)(u:ℝ)(k:ℤ):Shift (anchor h u) ((k:ℝ)*h):=by
 intro x
 have e:(x+k*h-u)/h=(x-u)/h+k:=by field_simp <;> ring
 unfold anchor;rw [e,Int.floor_add_intCast];push_cast;ring
def sample (A B L H h u v:ℝ):ℝ:=gridArea A B h L H (anchor h u) (anchor h v)
theorem real_rate (A B L H u v:ℝ){h:ℝ}(ap:0≤A)(bp:0≤B)(lp:0≤L)(jp:0≤H)(hp:0<h):
 |sample A B L H h u v-beamArea (2*A) (4*B) L H|≤
 8*amplitude A B L H*(rateP A B L H*h)+8*(rateP A B L H*h)^2:=
 abs_le.mpr (three_probe_rate A B h L H (anchor h u) (anchor h v) ap bp hp.le lp jp
      (anchor_covers hp u) (anchor_covers hp v))
/-- Frequencies and offsets can be completely unrelated from one
resolution to the next. Even a detector screen exactly at the
limiting continuous focal time is covered by this convergence. -/
theorem real_limit (A B L H:ℝ)(ap:0≤A)(bp:0≤B)(lp:0≤L)(jp:0≤H)
 (h u v:ℕ→ℝ)(hp:∀k,0<h k)(small:Tendsto h atTop (𝓝 0)):
 Tendsto (fun k=>sample A B L H (h k) (u k) (v k)) atTop (𝓝 (beamArea (2*A) (4*B) L H)):=by
 let rate:=rateP A B L H
 let C:=8*amplitude A B L H
 have zero:Tendsto (fun k=>rate*h k) atTop (𝓝 0):=by simpa using small.const_mul rate
 have rate0:Tendsto (fun k=>C*(rate*h k)+8*(rate*h k)^2) atTop (𝓝 0):=by
   simpa using (zero.const_mul C).add ((zero.pow 2).const_mul 8)
 apply Metric.tendsto_atTop.mpr;intro ε ep
 obtain ⟨N,hN⟩:=eventually_atTop.mp (rate0.eventually_lt_const ep)
 refine ⟨N,fun n hn=>?_⟩
 rw [Real.dist_eq];exact (real_rate A B L H (u n) (v n) ap bp lp jp (hp n)).trans_lt (hN n hn)
theorem sample_continuous (A B L h u v:ℝ):Continuous (fun H=>sample A B L H h u v):=by
 have e: (fun H=>sample A B L H h u v)=
   (fun H=>
   let q:=post A B h L (anchor h u) (anchor h v)
   let X:=relativeRay (q 1 0) (q 0 0);let Y:=relativeRay (q 0 1) (q 0 0)
   area X.p Y.p+H*(area X.v Y.p+area X.p Y.v)+H^2*area X.v Y.v):=by
     funext H;exact measured_polynomial ..
 rw [e];fun_prop
private theorem finite_bracket (A B L U V:ℝ)(ap:0≤A)(bp:0≤B)(lp:0≤L)
 (up:0≤U)(uv:U<V)(positive:0<beamArea (2*A) (4*B) L U)
 (negative:beamArea (2*A) (4*B) L V<0)(h u v:ℕ→ℝ)(hp:∀k,0<h k)
 (small:Tendsto h atTop (𝓝 0)):
 ∀ᶠk in atTop,∃ t∈Ioo U V,sample A B L t (h k) (u k) (v k)=0:=by
 have P:=real_limit A B L U ap bp lp up h u v hp small
 have Q:=real_limit A B L V ap bp lp (up.trans uv.le) h u v hp small
 filter_upwards [P.eventually_const_lt positive,Q.eventually_lt_const negative] with k pk qk
 let f:=fun H=>sample A B L H (h k) (u k) (v k)
 obtain ⟨t,mem,eq⟩:=intermediate_value_Icc' uv.le (sample_continuous A B L (h k) (u k) (v k)).continuousOn
   (show (0:ℝ)∈Icc (f V) (f U) from ⟨qk.le,pk.le⟩)
 refine ⟨t,⟨lt_of_le_of_ne mem.1 ?_,lt_of_le_of_ne mem.2 ?_⟩,eq⟩
 · rintro rfl;exact (ne_of_gt pk) eq
 · rintro rfl;exact (ne_of_lt qk) eq
/-- Every fixed bracket surrounding the smooth focal screen eventually
contains an actual zero of the finite three-ray determinant. This is
not claimed to make the finite-cell pointwise Jacobi field focus. -/
theorem finite_focus_near (A B L F:ℝ)(ap:0<A)(bp:0≤B)(lp:0≤L)(early:2*A*L<1)
 (fp:0<F)(focus:beamArea (2*A) (4*B) L F=0)
 (U V:ℝ)(up:0≤U)(left:U<F)(right:F<V)(h u v:ℕ→ℝ)(hp:∀k,0<h k)
 (small:Tendsto h atTop (𝓝 0)):
 ∀ᶠk in atTop,∃t∈Ioo U V,sample A B L t (h k) (u k) (v k)=0:=by
 have a:0<2*A:=by positivity
 have P:=area_strict (b:=4*B) a lp early up left
 have Q:=area_strict (b:=4*B) a lp early fp.le right
 rw [focus] at P Q
 exact finite_bracket A B L U V ap.le bp lp up (left.trans right) P Q h u v hp small
/-- Exact at every resolution h=1/(2n), n≥1, with two arbitrary
origins. No limit or finite-difference derivative is needed. -/
theorem exact_bracket_grid (n:ℕ)(np:0<n)(u v H:ℝ):
 let h:=1/(2*(n:ℝ));16*sample (1/2) (1/2) (1/2) H h u v=13-(8*H+1)^2:=by
 let h:ℝ:=1/(2*(n:ℝ))
 have nr:0<(n:ℝ):=by exact_mod_cast np
 have hp:0<h:=by unfold h;positivity
 have half:(n:ℝ)*h=1/2:=by dsimp [h];field_simp
 have Sh(a):Shift (anchor h a) (1/2):=by
   have p:=anchor_shift hp a (n:ℤ)
   simpa only [Int.cast_natCast,half] using p
 exact focus_square (h:=h) (H:=H) (by norm_num : (2:ℝ)*(1/2)=1) (Sh u) (Sh v)
theorem exact_focus (n:ℕ)(np:0<n)(u v:ℝ):
 let h:=1/(2*(n:ℝ));let F:=(Real.sqrt 13-1)/8
 (3/10:ℝ)<F ∧ F<(1/3:ℝ) ∧
 ∀H:ℝ,0≤H→(sample (1/2) (1/2) (1/2) H h u v=0 ↔ H=F):=by
 let F:ℝ:=(Real.sqrt 13-1)/8
 have e:=Real.sq_sqrt (show (0:ℝ)≤13 by norm_num)
 have pos:=Real.sqrt_nonneg (13:ℝ)
 have L:(3/10:ℝ)<F:=by dsimp [F];nlinarith
 have U:F<(1/3:ℝ):=by dsimp [F];nlinarith
 refine ⟨L,U,?_⟩
 intro H H0
 have D:=exact_bracket_grid n np u v H
 try dsimp only at D
 change sample (1/2) (1/2) (1/2) H (1/(2*(n:ℝ))) u v=0 ↔ H=F
 constructor
 · intro Z;rw [Z] at D
   have ss: (8*H+1)^2=(Real.sqrt 13)^2:=by nlinarith
   have same:8*H+1=Real.sqrt 13:=by
     have hh:(8*H+1)^2=(13:ℝ):=by nlinarith
     have rr:=congrArg Real.sqrt hh
     rwa [Real.sqrt_sq (by linarith : (0:ℝ)≤8*H+1)] at rr
   dsimp [F];linarith
 · intro E;subst H;dsimp [F] at D ⊢;nlinarith
#print axioms real_limit
#print axioms finite_focus_near
#print axioms exact_focus
end LQG.Continuum.NullBeamReal
