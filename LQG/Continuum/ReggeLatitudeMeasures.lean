import LQG.Continuum.ReggeLatitudeFrusta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic
/-! Interior latitude caps, not just the Euler characteristic. At a
fixed physical latitude, the cumulative vertex Regge curvature of an
inscribed regular m-gon sphere tends to the round Gaussian curvature
measure. The exact normalized Euclidean area of each trapezoidal band
is pinched uniformly in latitude. Consequently the selected 4D
product-of-caps scalar-curvature integrals recover the smooth product.
No claim about general spin-foam dynamics or the Einstein measure. -/
noncomputable section
open Filter Real Finset
open scoped Topology
namespace LQG.Continuum.LatitudeRegge
def localAngleDefect (a p q:ℝ):ℝ:=2*π-2*arccos (sin a*p)-2*arccos (-(sin a*q))
theorem vertex_turn (a p q:ℝ):
 localAngleDefect a p q=2*(arcsin (sin a*p)-arcsin (sin a*q)):=by
 simp only [localAngleDefect,arccos_eq_pi_div_two_sub_arcsin,arcsin_neg];ring

/-- m identical vertices in each nonpolar ring. The bottom of the
partial cap is the midpoint of its last band; the north pole has
apex opening 2·asin(sin(a)·cos(first midpoint)). -/
def capK (m a theta:ℝ):ℝ:=2*π-2*m*arcsin (sin a*cos theta)
theorem next_ring (m a p q:ℝ):
 capK m a p+m*localAngleDefect a (cos p) (cos q)=capK m a q:=by
 rw [vertex_turn];unfold capK;ring

def areaFactor (a d q:ℝ):ℝ:=sinc a*cos d*√(1-(sin a)^2*q^2)
def lowFactor (a d:ℝ):ℝ:=sinc a*cos d*cos a
theorem actual_area_factor (m:ℕ){rad theta a d:ℝ}(count:(m:ℝ)*a=π)(ap:0<a):
 polyAreaSq m rad (cos theta) (sin theta) (cos d) (sin d) (cos a) (sin a) =
 (smoothArea π rad (cos theta) (sin theta) (cos d) (sin d)*
   areaFactor a d (cos theta))^2:=by
 have cc:cos a*cos a+sin a*sin a=1:=by nlinarith only [sin_sq_add_cos_sq a]
 have qc:cos theta*cos theta+sin theta*sin theta=1:=by nlinarith only [sin_sq_add_cos_sq theta]
 have X:=area_ratio_squared (m:ℝ) π rad _ _ (cos d) (sin d) _ _ cc qc
 have ql:cos theta^2 ≤ 1:=by nlinarith [sin_sq_add_cos_sq theta,sq_nonneg (sin theta)]
 have s:sin a^2*cos theta^2 ≤ sin a^2:=by simpa using mul_le_mul_of_nonneg_left ql (sq_nonneg (sin a))
 have non:0 ≤ 1-sin a^2*cos theta^2:=by nlinarith [sin_sq_add_cos_sq a,sq_nonneg (cos a)]
 have ms:(m:ℝ)*sin a=π*sinc a:=by rw [←count,sinc_of_ne_zero ap.ne'];field_simp
 rw [ms] at X
 have H:=Real.sq_sqrt non
 unfold areaFactor;rw [mul_pow,mul_pow,mul_pow,H]
 nlinarith only [X,Real.pi_pos]

/-- Bound both the numerator and the denominator without dividing
by areas of individual tiny bands. -/
theorem uniform_band {a D d q:ℝ}(ap:0<a)(ah:a ≤ π/2)(dp:0 ≤ d)
 (dd:d ≤ D)(dh:D ≤ π/2)(qbound:|q| ≤ 1):
 lowFactor a D ≤ areaFactor a d q ∧ areaFactor a d q ≤ 1:=by
 have hp:=Real.pi_pos
 have sc:0 ≤ sinc a:=by rw [sinc_of_ne_zero ap.ne'];exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi ap.le (by linarith)) ap.le
 have ca:0 ≤ cos a:=cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) ah
 have cD:0 ≤ cos D:=cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) dh
 have cd:0 ≤ cos d:=cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (dd.trans dh)
 have dx:cos D ≤ cos d:=cos_le_cos_of_nonneg_of_le_pi dp (by linarith) dd
 have q2:q^2 ≤ 1:=by have h:|q|^2 ≤ (1:ℝ)^2:=(sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr qbound;simpa using h
 have y:=mul_le_mul_of_nonneg_left q2 (sq_nonneg (sin a))
 have small:cos a ≤ √(1-sin a^2*q^2):=Real.le_sqrt_of_sq_le (by nlinarith only [y,sin_sq_add_cos_sq a])
 have large:√(1-sin a^2*q^2) ≤ 1:=(Real.sqrt_le_left zero_le_one).mpr (by nlinarith [mul_nonneg (sq_nonneg (sin a)) (sq_nonneg q)])
 have w:sinc a*cos d ≤ 1:=by simpa using mul_le_mul (sinc_le_one a) (cos_le_one d) cd zero_le_one
 constructor
 · exact mul_le_mul (mul_le_mul_of_nonneg_left dx sc) small ca (mul_nonneg sc cd)
 · simpa [areaFactor] using mul_le_mul w large (sqrt_nonneg _) zero_le_one

/-- Cap with arbitrary (including irregular) meridional mesh. If
theta_i..theta_(i+1) is a band, use w(i)=2πR²(cos theta_i−cos theta_(i+1));
the smooth comparison areas telescope over the cap. -/
theorem area_window {ι:Type*}(s:Finset ι)(w d q:ι→ℝ){a D:ℝ}
 (ap:0<a)(ah:a ≤ π/2)(dh:D ≤ π/2)
 (bands:∀i∈s,0 ≤ w i ∧ 0 ≤ d i ∧ d i ≤ D ∧ |q i| ≤ 1):
 lowFactor a D*(∑i∈s,w i) ≤ ∑i∈s,w i*areaFactor a (d i) (q i) ∧
 (∑i∈s,w i*areaFactor a (d i) (q i)) ≤ ∑i∈s,w i:=by
 constructor
 · rw [mul_sum];apply sum_le_sum;intro i hi
   obtain ⟨wa,db,dc,qd⟩:=bands i hi
   simpa only [mul_comm (w i)] using mul_le_mul_of_nonneg_right (uniform_band ap ah db dc dh qd).1 wa
 · apply sum_le_sum;intro i hi
   obtain ⟨wa,db,dc,qd⟩:=bands i hi
   simpa only [mul_one] using mul_le_mul_of_nonneg_left (uniform_band ap ah db dc dh qd).2 wa

private theorem arcsin_slope : HasDerivAt Real.arcsin 1 0:=by
 simpa using (Real.hasDerivAt_arcsin (by norm_num: (0:ℝ)≠ -1) (by norm_num: (0:ℝ)≠1))
theorem curvature_cap_limit (m a θ:ℕ→ℝ){q:ℝ}(size:∀n,m n*a n=π)
 (grid:Tendsto a atTop (𝓝 0))(mid:Tendsto θ atTop (𝓝 q)):
 Tendsto (fun n=>capK (m n) (a n) (θ n)) atTop (𝓝 (2*π*(1-cos q))):=by
 let u:=fun n=>sin (a n)*cos (θ n)
 have T:Tendsto u atTop (𝓝 0):=by simpa [u] using grid.sin.mul mid.cos
 have S:Tendsto (fun n=>dslope Real.arcsin 0 (u n)) atTop (𝓝 1):=by
   have C:ContinuousAt (dslope Real.arcsin 0) 0:=
     continuousAt_dslope_same.mpr arcsin_slope.differentiableAt
   simpa only [dslope_same,arcsin_slope.deriv] using C.tendsto.comp T
 have B:Tendsto (fun n=>sinc (a n)) atTop (𝓝 1):=by simpa using continuous_sinc.continuousAt.tendsto.comp grid
 have rep (n:ℕ):m n*arcsin (u n)=π*sinc (a n)*cos (θ n)*dslope Real.arcsin 0 (u n):=by
   have h: (u n)*dslope Real.arcsin 0 (u n)=Real.arcsin (u n):=by simpa using sub_smul_dslope Real.arcsin 0 (u n)
   have s: a n*sinc (a n)=sin (a n):=by rw [sinc_eq_dslope];simpa using sub_smul_dslope Real.sin 0 (a n)
   rw [←h,←size n]
   change m n*(sin (a n)*cos (θ n)*_)=(m n*a n)*sinc (a n)*cos (θ n)*_
   rw [←s];ring
 have L:Tendsto (fun n=>m n*arcsin (u n)) atTop (𝓝 (π*cos q)):=by
   simp_rw [rep]
   simpa using ((B.const_mul π).mul mid.cos).mul S
 convert tendsto_const_nhds.sub (L.const_mul 2) using 1 <;> dsimp [capK,u] <;> ring

/-- A physical cap beginning at the pole and ending at one of the
mesh latitudes. Only the first tiles+1 values are used. -/
structure MeridianMesh where
 tiles:ℕ
 θ:ℕ→ℝ
 pole:θ 0=0
 inside:∀i,i ≤ tiles→0 ≤ θ i ∧ θ i ≤ π
 increasing:∀i,i<tiles→θ i ≤ θ (i+1)

def halfWidth (M:MeridianMesh)(i:ℕ):ℝ:=(M.θ (i+1)-M.θ i)/2
def midCos (M:MeridianMesh)(i:ℕ):ℝ:=cos ((M.θ (i+1)+M.θ i)/2)
def bandWeight (rad:ℝ)(M:MeridianMesh)(i:ℕ):ℝ:=
 2*π*rad^2*(cos (M.θ i)-cos (M.θ (i+1)))
def actualCapArea (rad a:ℝ)(M:MeridianMesh):ℝ:=
 ∑i∈range M.tiles,bandWeight rad M i*areaFactor a (halfWidth M i) (midCos M i)
def roundArea (rad θ:ℝ):ℝ:=2*π*rad^2*(1-cos θ)
theorem telescoped_area (rad:ℝ)(M:MeridianMesh):
 (∑i∈range M.tiles,bandWeight rad M i)=roundArea rad (M.θ M.tiles):=by
 have T(n:ℕ):(∑i∈range n,(cos (M.θ i)-cos (M.θ (i+1))))=cos (M.θ 0)-cos (M.θ n):=by
   induction n with
   | zero=>simp
   | succ n ih=>rw [sum_range_succ,ih];ring
 simp only [bandWeight,←mul_sum,T,M.pole,cos_zero,roundArea]
theorem cap_area_window (rad a D:ℝ)(M:MeridianMesh)(ap:0<a)(ah:a ≤ π/2)(dh:D ≤ π/2)
 (mesh:∀i,i<M.tiles→halfWidth M i ≤ D):
 lowFactor a D*roundArea rad (M.θ M.tiles) ≤ actualCapArea rad a M ∧
 actualCapArea rad a M ≤ roundArea rad (M.θ M.tiles):=by
 have H:=area_window (range M.tiles) (bandWeight rad M) (halfWidth M) (midCos M) ap ah dh
 rw [telescoped_area] at H
 apply H;intro i hi
 have ht:=mem_range.mp hi
 have z:=M.increasing i ht
 have c:=cos_le_cos_of_nonneg_of_le_pi (M.inside i ht.le).1 (M.inside (i+1) (by omega)).2 z
 refine ⟨?_,?_,mesh i ht,abs_cos_le_one _⟩
 · unfold bandWeight;exact mul_nonneg (by positivity) (sub_nonneg.mpr c)
 · unfold halfWidth;linarith

theorem polyhedral_cap_area_limit (rad:ℝ)(M:ℕ→MeridianMesh)(a D:ℕ→ℝ){θ:ℝ}
 (az:Tendsto a atTop (𝓝 0))(mer:Tendsto D atTop (𝓝 0))
 (ends:Tendsto (fun n=>(M n).θ (M n).tiles) atTop (𝓝 θ))
 (meshes:∀ᶠn in atTop,0<a n ∧ a n ≤ π/2 ∧ D n ≤ π/2 ∧
  ∀i,i<(M n).tiles→halfWidth (M n) i ≤ D n):
 Tendsto (fun n=>actualCapArea rad (a n) (M n)) atTop (𝓝 (roundArea rad θ)):=by
 have B:Tendsto (fun n=>roundArea rad ((M n).θ (M n).tiles)) atTop (𝓝 (roundArea rad θ)):=by
   exact ((tendsto_const_nhds.sub ends.cos).const_mul _)
 have low:Tendsto (fun n=>lowFactor (a n) (D n)) atTop (𝓝 1):=by
   have c:Tendsto (fun n=>sinc (a n)) atTop (𝓝 1):=by
     simpa using continuous_sinc.continuousAt.tendsto.comp az
   simpa [lowFactor] using ((c.mul mer.cos).mul az.cos)
 have W:=meshes.mono (fun n h=>cap_area_window rad _ _ (M n) h.1 h.2.1 h.2.2.1 h.2.2.2)
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [one_mul] using low.mul B) B (W.mono fun _ h=>h.1) (W.mono fun _ h=>h.2)

theorem curvature_volume_product_limit (k₁ k₂ a₁ a₂:ℕ→ℝ){K₁ K₂ A₁ A₂ R₁ R₂:ℝ}
 (h₁:Tendsto k₁ atTop (𝓝 K₁))(h₂:Tendsto k₂ atTop (𝓝 K₂))
 (v₁:Tendsto a₁ atTop (𝓝 A₁))(v₂:Tendsto a₂ atTop (𝓝 A₂))
 (law₁:K₁*R₁^2=A₁)(law₂:K₂*R₂^2=A₂)
 (r₁:R₁≠0)(r₂:R₂≠0)(p₁:A₁≠0)(p₂:A₂≠0):
 Tendsto (fun n=>2*(k₁ n*a₂ n+a₁ n*k₂ n)/(a₁ n*a₂ n)) atTop (𝓝 (2/R₁^2+2/R₂^2)):=by
 have h:=(((h₁.mul v₂).add (v₁.mul h₂)).const_mul 2).div (v₁.mul v₂) (mul_ne_zero p₁ p₂)
 convert h using 1
 field_simp [p₁,p₂,r₁,r₂];nlinarith [law₁,law₂]

#print axioms polyhedral_cap_area_limit
#print axioms curvature_cap_limit
#print axioms area_window
end LQG.Continuum.LatitudeRegge
