import LQG.Kinematics.AnalyticAtlasRigidity
/-! A concrete falsifiable boundary of the mixed atlas. A rigid quarter rotation
in the (x,y) plane is a globally real-analytic orientation-preserving isometry,
yet it fails the atlas criterion: an x-parabola becomes a sideways parabola.
In fact an admissible analytic map with affine first row may not tilt that row
toward y or z. This concerns the chosen path category, not general AL theory. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Cut.Image.Tilt
open PL Set Filter GermDiff
set_option backward.isDefEq.respectTransparency false
def bend (a b t:ℝ):ℝ:=(t^2-a*t)/b
theorem analytic_bend (a b:ℝ):AnalyticOnNhd ℝ (bend a b) univ:=by
  intro t _;unfold bend;fun_prop
def curveY (a b:ℝ):Track:=.X ⟨bend a b,fun _=>0,analytic_bend a b,analyticOnNhd_const⟩
def curveZ (a b:ℝ):Track:=.X ⟨fun _=>0,bend a b,analyticOnNhd_const,analytic_bend a b⟩
theorem quadratic_impossible (F:Point≃ₜPoint) (A:AnalyticOnNhd ℝ F univ) (h:HasGerms F)
    (c:Track) (k:ℝ) (row:∀t:ℝ,F (point c t) 0=t^2+k):False:=by
  rcases first_coord F A h c with inj|⟨a,constant⟩
  · have e:(1:ℝ)=-1:=inj ((row 1).trans ((show (1:ℝ)^2+k=(-1)^2+k by ring).trans (row (-1)).symm))
    linarith
  · have u:=constant 0;have v:=constant 1;rw [row] at u v;linarith
theorem no_affine_tilt (F:Point≃ₜPoint) (A:AnalyticOnNhd ℝ F univ) (h:HasGerms F)
    (a b d k:ℝ) (row:∀p:Point,F p 0=a*p 0+b*p 1+d*p 2+k):b=0 ∧ d=0:=by
  constructor
  · by_contra nb;apply quadratic_impossible F A h (curveY a b) k;intro t;rw [row]
    change a*t+b*((t^2-a*t)/b)+d*0+k=t^2+k;field_simp [nb];ring
  · by_contra nd;apply quadratic_impossible F A h (curveZ a d) k;intro t;rw [row]
    change a*t+b*0+d*((t^2-a*t)/d)+k=t^2+k;field_simp [nd];ring
def turn (p:Point):Point:=![p 1,-p 0,p 2]
def back (p:Point):Point:=![-p 1,p 0,p 2]
theorem turn_analytic:AnalyticOnNhd ℝ turn univ:=by
  intro p _;apply analyticAt_pi_iff.mpr;intro i
  have ev (j:Fin 3):AnalyticAt ℝ (fun q:Point=>q j) p:=((LinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℝ) j).toContinuousLinearMap).analyticAt p
  fin_cases i;exact ev 1;exact (ev 0).neg;exact ev 2
theorem back_analytic:AnalyticOnNhd ℝ back univ:=by
  intro p _;apply analyticAt_pi_iff.mpr;intro i
  have ev (j:Fin 3):AnalyticAt ℝ (fun q:Point=>q j) p:=((LinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℝ) j).toContinuousLinearMap).analyticAt p
  fin_cases i;exact (ev 1).neg;exact ev 0;exact ev 2
def rotation:Point≃ₜPoint where
  toFun:=turn
  invFun:=back
  left_inv p:=by funext i;fin_cases i <;> simp [turn,back]
  right_inv p:=by funext i;fin_cases i <;> simp [turn,back]
  continuous_toFun:=continuousOn_univ.mp turn_analytic.continuousOn
  continuous_invFun:=continuousOn_univ.mp back_analytic.continuousOn
theorem euclidean (p q:Point):∑ i:Fin 3,(rotation p i-rotation q i)^2=∑ i:Fin 3,(p i-q i)^2:=by
  simp [Fin.sum_univ_three,rotation,turn];ring
theorem rotation_excluded:rotation∉GermDiff.spatial:=by
  intro h;have r:∀p:Point,rotation p 0=0*p 0+1*p 1+0*p 2+0:=by intro p;change p 1=_;ring
  exact one_ne_zero (no_affine_tilt rotation turn_analytic ((geometry_only rotation).mp h).2.2.1 0 1 0 0 r).1
#print axioms no_affine_tilt
#print axioms euclidean
#print axioms rotation_excluded
end LQG.Kinematics.Graph.Curved.Atlas.Cut.Image.Tilt
