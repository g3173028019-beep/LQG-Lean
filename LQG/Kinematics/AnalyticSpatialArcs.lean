import LQG.Kinematics.PolynomialSpatialArcs
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
/-! Actual real-analytic embedded curve carriers, (t,f(t),g(t)), for
globally real-analytic f,g not simultaneously affine. Distinct carriers do
not share arc segments. They can intersect infinitely often on the whole
line, e.g. helices, but have finitely many intersections on every compact
edge. This is a chosen analytic graph category, not every local analytic
arc or immersed circle in an arbitrary analytic 3-manifold. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved
open Filter PL Polynomial AffineSubspace
open scoped Polynomial
def evalFn (P:ℝ[X]) (x:ℝ):ℝ:=P.eval x
@[ext] structure AnalyticCurve where
  y:ℝ→ℝ
  z:ℝ→ℝ
  yAnalytic:AnalyticOnNhd ℝ y Set.univ
  zAnalytic:AnalyticOnNhd ℝ z Set.univ
  nonlinear:¬∃m b k c:ℝ,y=evalFn (affine m b) ∧ z=evalFn (affine k c)
def aSite (c:AnalyticCurve) (t:ℝ):Point:=![t,c.y t,c.z t]
theorem aSite_injective (c:AnalyticCurve):Function.Injective (aSite c):=fun _ _ e=>congrFun e 0
def Curve.analytic (c:Curve):AnalyticCurve where
  y:=evalFn c.y
  z:=evalFn c.z
  yAnalytic:=AnalyticOnNhd.eval_polynomial c.y
  zAnalytic:=AnalyticOnNhd.eval_polynomial c.z
  nonlinear:=by
    rintro ⟨m,b,k,e,hy,hz⟩
    exact c.nonlinear ⟨m,b,k,e,Polynomial.funext (congrFun hy),Polynomial.funext (congrFun hz)⟩
theorem eval_injective:Function.Injective Curve.analytic:=by
  intro c d h;apply Curve.ext
  · exact Polynomial.funext (congrFun (congrArg AnalyticCurve.y h))
  · exact Polynomial.funext (congrFun (congrArg AnalyticCurve.z h))

theorem analytic_coincidences {f g:ℝ→ℝ} (hf:AnalyticOnNhd ℝ f Set.univ) (hg:AnalyticOnNhd ℝ g Set.univ)
    (ne:f≠g) {K:Set ℝ} (compact:IsCompact K) : Set.Finite {t|t∈K ∧ f t=g t}:=by
  have A:∀ᶠ x in codiscreteWithin (Set.univ:Set ℝ),f x≠g x:=
    (hf.eqOn_or_eventually_ne_of_preconnected hg isPreconnected_univ).resolve_left (fun E=>ne (funext (fun x=>E (Set.mem_univ x))))
  have h:{x|f x≠g x}∈codiscreteWithin K:=Filter.codiscreteWithin_mono (Set.subset_univ K) A
  exact (compact.finite_sdiff_of_mem_codiscreteWithin h).subset (fun t ht=>⟨ht.1,fun neq=>neq ht.2⟩)
theorem analytic_mutual (c d:AnalyticCurve) (ne:c≠d) {K:Set ℝ} (compact:IsCompact K):
    Set.Finite {t|t∈K ∧ aSite c t∈Set.range (aSite d)}:=by
  have diff:c.y≠d.y ∨ c.z≠d.z:=by by_contra! eq;exact ne (AnalyticCurve.ext eq.1 eq.2)
  rcases diff with hy|hz
  · apply (analytic_coincidences c.yAnalytic d.yAnalytic hy compact).subset;rintro t ⟨ht,s,hs⟩
    obtain rfl:=(show s=t from congrFun hs 0);exact ⟨ht,(congrFun hs 1).symm⟩
  · apply (analytic_coincidences c.zAnalytic d.zAnalytic hz compact).subset;rintro t ⟨ht,s,hs⟩
    obtain rfl:=(show s=t from congrFun hs 0);exact ⟨ht,(congrFun hs 2).symm⟩
private theorem interpolate {u v p:Point} (h:v 0≠u 0) (hp:p∈carrier u v) (i:Fin 3):
    p i=evalFn (linePoly u v i) (p 0):=by
  obtain ⟨s,rfl⟩:=mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
  simp [evalFn,linePoly,affine,intercept,slope,AffineMap.lineMap_apply_module',smul_eq_mul]
  field_simp [sub_ne_zero.mpr h];ring
theorem analytic_mixed (c:AnalyticCurve) (u v:Point) {K:Set ℝ} (compact:IsCompact K):
    Set.Finite {t|t∈K ∧ aSite c t∈carrier u v}:=by
  by_cases h:v 0=u 0
  · apply (Set.finite_singleton (u 0)).subset;intro t ht
    obtain ⟨s,hs⟩:=mem_affineSpan_pair_iff_exists_lineMap_eq.mp ht.2
    have e:=congrFun hs 0;change t=u 0
    simpa [aSite,AffineMap.lineMap_apply_module',smul_eq_mul,h] using e.symm
  · have diff:c.y≠evalFn (linePoly u v 1) ∨ c.z≠evalFn (linePoly u v 2):=by
      by_contra! e;exact c.nonlinear ⟨_,_,_,_,e.1,e.2⟩
    rcases diff with yy|zz
    · apply (analytic_coincidences c.yAnalytic (AnalyticOnNhd.eval_polynomial _) yy compact).subset
      exact fun t ht=>⟨ht.1,interpolate h ht.2 1⟩
    · apply (analytic_coincidences c.zAnalytic (AnalyticOnNhd.eval_polynomial _) zz compact).subset
      exact fun t ht=>⟨ht.1,interpolate h ht.2 2⟩

def helix:AnalyticCurve where
  y:=Real.sin
  z:=Real.cos
  yAnalytic:=fun _ _=>Real.analyticAt_sin
  zAnalytic:=fun _ _=>Real.analyticAt_cos
  nonlinear:=by
    rintro ⟨m,b,_,_,h,_⟩
    have h₀:=congrFun h 0;have hπ:=congrFun h Real.pi;have hhalf:=congrFun h (Real.pi/2)
    simp [evalFn,affine] at h₀ hπ hhalf
    have z:m=0:=by rcases mul_eq_zero.mp (show m*Real.pi=0 by linarith) with e|e;exact e;exact False.elim (Real.pi_pos.ne' e)
    rw [z] at hhalf;norm_num at hhalf;linarith
#print axioms analytic_mutual
#print axioms analytic_mixed
#print axioms helix
end LQG.Kinematics.Graph.Curved
