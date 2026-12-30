import LQG.Continuum.PachnerDeficit
/-! Check the sign and magnitude of the unique bulk Hessian independently of
the paper's closed Hessian: differentiate the Schläfli first variation
4 A'(s) ε(s), holding all fourteen boundary squared lengths fixed. All four
hinges are timelike, so √(signed area squared)/i is the ordinary positive A.
Only the standard Regge first-variation rule is taken from the literature. -/
noncomputable section
namespace LQG.Continuum.Pachner42
open Real
def areaRate (c s:ℝ):ℝ:=(s/2-c)/(4*sqrt (-s*midpointNorm c s))
def bulkGradient (c d e s:ℝ):ℝ:=4*(areaRate c s*delta c d e s)
theorem areaRate_diff (c s:ℝ)(K:0< -s*midpointNorm c s):DifferentiableAt ℝ (areaRate c) s:=by
  have h:HasDerivAt (midpointNorm c) (-(1/4)) s:=by
    exact ((hasDerivAt_id s).div_const 4).const_sub c
  have a:=(((hasDerivAt_id s).neg).mul h).sqrt K.ne'
  exact ((((hasDerivAt_id s).div_const 2).sub_const c).div (a.const_mul 4)
    (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr K).ne')).differentiableAt
theorem bulk_deriv (c d e s:ℝ)(H:midpointNorm c s≠0)(K:0< -s*midpointNorm c s)
   (K₁:(Z c d e s)^2<X c d s*Y c e s)(K₂:(W c d e s)^2<Y c e s*Y c e s)
   (flat:delta c d e s=0):
     HasDerivAt (bulkGradient c d e) (4*(areaRate c s *deltaRate c d e s)) s:=by
  apply ((((areaRate_diff c s K).hasDerivAt.mul (delta_deriv c d e s H K₁ K₂)).const_mul 4)).congr_deriv
  simp [flat]
private theorem rootA:√((1024:ℝ)/9)=32/3:=(Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
theorem flat_A:delta 11 32 32 (-4)=0:=by
  apply flat_check _ _ _ _ (1/2) (by norm_num) (by norm_num)
  all_goals norm_num [X,Y,Z,W,pairProj,midpointNorm,rootA,Real.sqrt_div]
theorem flat_B:delta (-1) 8 (-12) 4=0:=by
  have u:0<sqrt 96:=by positivity
  apply flat_check _ _ _ _ (8/sqrt 96) (by positivity)
      ((div_le_iff₀ u).2 (by simpa using (Real.le_sqrt_of_sq_le (by norm_num:(8:ℝ)^2≤96))))
  · norm_num [X,Y,Z,W,pairProj,midpointNorm];ring
  · norm_num [X,Y,Z,W,pairProj,midpointNorm,div_pow,Real.sq_sqrt (by norm_num:0≤(96:ℝ))]
theorem direct_A:HasDerivAt (bulkGradient 11 32 32) (13/32) (-4):=by
  have f:=bulk_deriv 11 32 32 (-4) (by norm_num [midpointNorm]) (by norm_num [midpointNorm])
     (by norm_num [X,Y,Z,pairProj,midpointNorm]) (by norm_num [Y,W,pairProj,midpointNorm]) flat_A
  apply f.congr_deriv
  have p:0<√(48:ℝ):=by positivity
  have q:0<√((256:ℝ)/3):=by positivity
  have r:√(48:ℝ)*√((256:ℝ)/3)=64:=by rw [←Real.sqrt_mul (by norm_num)];norm_num
  norm_num [areaRate,deltaRate,thetaRate,pairSlope,X,Y,Z,W,pairProj,midpointNorm]
  have rr:√(48:ℝ)=4*√3:=by rw [show (48:ℝ)=16*3 by norm_num,Real.sqrt_mul (by norm_num)];norm_num
  field_simp [p.ne',q.ne'];rw [rr];ring
theorem direct_B:HasDerivAt (bulkGradient (-1) 8 (-12)) (-3/8) 4:=by
  have f:=bulk_deriv (-1) 8 (-12) 4 (by norm_num [midpointNorm]) (by norm_num [midpointNorm])
     (by norm_num [X,Y,Z,pairProj,midpointNorm]) (by norm_num [Y,W,pairProj,midpointNorm]) flat_B
  apply f.congr_deriv
  have p:0<√(8:ℝ):=by positivity
  have q:0<√(32:ℝ):=by positivity
  have r:√(8:ℝ)*√(32:ℝ)=16:=by rw [←Real.sqrt_mul (by norm_num)];norm_num
  norm_num [areaRate,deltaRate,thetaRate,pairSlope,X,Y,Z,W,pairProj,midpointNorm]
  field_simp [p.ne',q.ne'];nlinarith
#print axioms direct_A
#print axioms direct_B
end LQG.Continuum.Pachner42
