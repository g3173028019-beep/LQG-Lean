import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! # Positive-root junction in the LQG-inspired black-hole/FLRW matching
Belo et al., arXiv:2611.14001v1, (5), (22), (24)–(26), (63)–(64).
The Darmois–Israel junction is a model input. We distinguish its signed
extrinsic curvature from its squared Friedmann equation. R=x₀>0,
M=2m, units G=1. The radial coordinate y=√(1−R/x) regularizes the
continuity equation on each open expanding branch 0<y<1. -/
namespace LQG.Phenomenology.ShellJunction
open Real Set Filter
open scoped Topology
noncomputable section

def lapse (M x:ℝ):ℝ:=1-M/x
def radialFactor (R x:ℝ):ℝ:=1-R/x
def metricProduct (R x:ℝ):ℝ:=1/radialFactor R x
def shellAlpha (x σ:ℝ):ℝ:=1+4*π*x*σ
def positiveRoot (M R x u σ:ℝ):Prop:=
  0 ≤ lapse M x*radialFactor R x+u^2 ∧ shellAlpha x σ=Real.sqrt (lapse M x*radialFactor R x+u^2)

theorem oriented_friedmann_iff (M R x u σ:ℝ):positiveRoot M R x u σ ↔
    0 ≤ shellAlpha x σ ∧ u^2=(shellAlpha x σ)^2-lapse M x*radialFactor R x:=by
  unfold positiveRoot;constructor
  · rintro ⟨hr,h⟩;refine ⟨h ▸ Real.sqrt_nonneg _,?_⟩
    rw [h,Real.sq_sqrt hr];ring
  · rintro ⟨h0,he⟩;rw [show lapse M x*radialFactor R x+u^2=(shellAlpha x σ)^2 by linarith,Real.sqrt_sq h0];exact ⟨sq_nonneg _,rfl⟩

def radius (R y:ℝ):ℝ:=R/(1-y^2)
def sigmaFrom (R s:ℝ):ℝ:=s/(4*π*R)
def alpha (y s:ℝ):ℝ:=1+s/(1-y^2)

theorem coordinate (R y:ℝ) (hR:0<R) (hy:0<y) (h1:y<1):
    radialFactor R (radius R y)=y^2 ∧ 0<radius R y ∧
    HasDerivAt (radius R) (2*R*y/(1-y^2)^2) y:=by
  have hd:0<1-y^2:=by nlinarith [mul_pos (sub_pos.mpr h1) (show 0<1+y by linarith)]
  refine ⟨?_,div_pos hR hd,?_⟩
  · unfold radialFactor radius;field_simp;ring
  · unfold radius
    convert ((hasDerivAt_const y R).div (((hasDerivAt_id y).fun_pow 2).const_sub 1) hd.ne') using 1 <;> first | rfl | (dsimp;ring)

theorem alpha_physical (R y s:ℝ) (hR:0<R):
    shellAlpha (radius R y) (sigmaFrom R s) = alpha y s:=by
  unfold shellAlpha radius sigmaFrom alpha;field_simp [Real.pi_ne_zero,hR.ne']

theorem log_metric (R x:ℝ) (hR:0<R) (hx:R<x):
    HasDerivAt (metricProduct R) (-R/(x-R)^2) x ∧
    (-R/(x-R)^2)/(metricProduct R x) = -R/(x*(x-R)):=by
  have hx0:0<x:=hR.trans hx
  have hD:0<radialFactor R x:=by unfold radialFactor;have:= (div_lt_one hx0).mpr hx;linarith
  constructor
  · have hr:HasDerivAt (radialFactor R) (R/x^2) x:=by
      unfold radialFactor;convert (((hasDerivAt_const x R).div (hasDerivAt_id x) hx0.ne').const_sub 1) using 1 <;> first | rfl | (dsimp;ring)
    unfold metricProduct;convert ((hasDerivAt_const x (1:ℝ)).div hr hD.ne') using 1
    unfold radialFactor;field_simp;ring
  · unfold metricProduct radialFactor;field_simp <;> ring

/-- Open-radius continuity, after dividing by a nonzero H. No division
by H is made at a bounce. w is surface p/σ. -/
def radialODE (R w x σ:ℝ):ℝ:=
  R*(1+4*π*x*σ)/(8*π*x^2*(x-R))-2*(1+w)*σ/x

def eqY (w y s:ℝ):ℝ:=(1-y^2+s)/y-4*(1+w)*y*s/(1-y^2)

theorem transformed_continuity (R w y:ℝ) (σ:ℝ→ℝ) (hR:0<R) (hy:0<y) (h1:y<1)
    (hd:HasDerivAt σ (radialODE R w (radius R y) (σ (radius R y))) (radius R y)):
    HasDerivAt (fun z=>4*π*R*σ (radius R z))
      (eqY w y (4*π*R*σ (radius R y))) y:=by
  have hr:0<1-y^2:=by nlinarith [mul_pos (sub_pos.mpr h1) (show 0<1+y by linarith)]
  have hc:=((hd.comp y (coordinate R y hR hy h1).2.2).const_mul (4*π*R))
  have hx:radius R y-R=R*y^2/(1-y^2):=by unfold radius;field_simp;ring
  convert hc using 1 <;> try rfl
  unfold radialODE eqY;rw [hx];unfold radius;field_simp [Real.pi_ne_zero,hr.ne',hR.ne',hy.ne'];ring

end
end LQG.Phenomenology.ShellJunction
#print axioms LQG.Phenomenology.ShellJunction.transformed_continuity
