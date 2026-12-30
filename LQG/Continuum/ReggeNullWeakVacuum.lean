import LQG.Continuum.ReggeNullCombBoundary
import LQG.Continuum.ReggeNullWaveTidalMeasures
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
/-! Actual interval integrals across the affine null-wave gluing.
The curvature comb follows from the distributional second derivative
of the piecewise affine Penrose shift; the weak vacuum statement
below uses arbitrary separable Lipschitz probes, not just normalization
or tests constant on every lattice strip. -/
noncomputable section
open Filter Finset Real MeasureTheory
open scoped Topology Interval
namespace LQG.Continuum.NullWaveIntegral
open HingeComb
def affine (h:ℝ)(j:ℕ)(x:ℝ):ℝ:=slope h j*x-(knot h j)*(knot h (j+1))
private theorem endpoints (h:ℝ)(j:ℕ):
 affine h j (knot h j)=(knot h j)^2 ∧
 affine h j (knot h (j+1))=(knot h (j+1))^2:=by
 simp only [affine,slope,knot,Nat.cast_succ];constructor <;> ring
theorem true_strip_integral (h:ℝ)(j:ℕ)(f df ddf:ℝ→ℝ)
 (D:∀x,HasDerivAt f (df x) x)(DD:∀x,HasDerivAt df (ddf x) x)(cc:Continuous ddf):
 (∫x in knot h j..knot h (j+1),affine h j x*ddf x)=
 strip h (fun i=>f (knot h i)) (fun i=>df (knot h i)) j:=by
 have C:Continuous df:=continuous_iff_continuousAt.mpr (fun x=>(DD x).continuousAt)
 have S(x):HasDerivAt (affine h j) (slope h j) x:=by
   simpa [affine] using (((hasDerivAt_id x).const_mul (slope h j)).sub_const (knot h j*knot h (j+1)))
 have A:Continuous (affine h j):=continuous_iff_continuousAt.mpr (fun x=>(S x).continuousAt)
 have ibp:=intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt A.continuousOn C.continuousOn
   (fun x _=>S x) (fun x _=>DD x) (continuous_const.intervalIntegrable ..) (cc.intervalIntegrable ..)
 rw [ibp,intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt
   (fun x _=>D x) (C.intervalIntegrable ..),(endpoints h j).1,(endpoints h j).2]
 rfl
theorem test_distribution (h:ℝ)(n:ℕ)(f df ddf:ℝ→ℝ)
 (D:∀x,HasDerivAt f (df x) x)(DD:∀x,HasDerivAt df (ddf x) x)(cc:Continuous ddf)
 (left:f 0=0)(right:f (knot h (n+1))=0)(normal:df (knot h (n+1))=0):
 through (fun j=>∫x in knot h j..knot h (j+1),affine h j x*ddf x) (n+1)=
 2*h*internal (fun i=>f (knot h i)) n:=by
 simp_rw [true_strip_integral h _ f df ddf D DD cc]
 exact no_boundary_sources h _ _ n (by simpa [knot] using left) right normal

def unitComb (f:ℝ→ℝ)(m:ℕ):ℝ:=
 (1/((m:ℝ)+1))*∑i∈range (m+1),f ((i:ℝ)/((m:ℝ)+1))
def unitArea (f:ℝ→ℝ):ℝ:=∫x:ℝ in 0..1,f x
/-- No derivatives of the probe are needed here: in any cell the
distance from its anchor is ≤h, giving a globally explicit O(h)
bound. The support may touch the end of the unit testing window if a
half-open comb convention is used. -/
theorem comb_error (f:ℝ→ℝ)(lf:ℝ≥0)(L:LipschitzWith lf f)(m:ℕ):
 |unitComb f m-unitArea f|≤lf/((m:ℝ)+1):=by
 let n:ℝ:=(m:ℝ)+1
 let h:ℝ:=1/n
 let z:=fun i:ℕ=>(i:ℝ)/n
 have np:0<n:=by dsimp [n];positivity
 have hp:0<h:=one_div_pos.mpr np
 have step(i):z (i+1)-z i=h:=by dsimp [z,h];push_cast;ring
 have right:z (m+1)=1:=by dsimp [z,n];push_cast;field_simp
 have left:z 0=0:=by simp [z]
 have joined:(∑i∈range (m+1),∫x in z i..z (i+1),f x)=unitArea f:=by
   rw [intervalIntegral.sum_integral_adjacent_intervals (fun i _=>L.continuous.intervalIntegrable ..),left,right];rfl
 have each(i):|h*f (z i)-(∫x in z i..z (i+1),f x)|≤(lf:ℝ)*h^2:=by
   have ord:z i≤z (i+1):=by linarith [step i]
   have err(x)(hx:x∈Set.uIoc (z i) (z (i+1))):‖f (z i)-f x‖≤lf*h:=by
     rw [Set.uIoc_of_le ord] at hx
     have lp:=L.dist_le_mul (z i) x
     rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hx.1.le)] at lp
     rw [Real.norm_eq_abs]
     exact lp.trans (mul_le_mul_of_nonneg_left (by linarith [hx.2,step i]) lf.coe_nonneg)
   have E:=intervalIntegral.norm_integral_le_of_norm_le_const err
   rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable ..) (L.continuous.intervalIntegrable ..),
     intervalIntegral.integral_const,step i,Real.norm_eq_abs,smul_eq_mul,abs_of_pos hp] at E
   nlinarith only [E]
 change |h*∑i∈range (m+1),f (z i)-unitArea f|≤_
 rw [←joined,Finset.mul_sum,←Finset.sum_sub_distrib]
 calc _ ≤ ∑i∈range (m+1),|h*f (z i)-(∫x in z i..z (i+1),f x)|:=Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑_∈range (m+1),(lf:ℝ)*h^2:=Finset.sum_le_sum (fun i _=>each i)
      _ = _:=by simp [h,n];field_simp;ring
theorem comb_converges (f:ℝ→ℝ)(lf:ℝ≥0)(L:LipschitzWith lf f):
 Tendsto (unitComb f) atTop (𝓝 (unitArea f)):=by
 have Z:Tendsto (fun m:ℕ=>(lf:ℝ)/((m:ℝ)+1)) atTop (𝓝 0):=by
   simpa [div_eq_mul_inv,one_div] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (lf:ℝ)
 apply Metric.tendsto_atTop.mpr;intro ε ep
 obtain ⟨N,H⟩:=eventually_atTop.mp (Z.eventually_lt_const ep)
 exact ⟨N,fun m hm=>by rw [Real.dist_eq];exact (comb_error f lf L m).trans_lt (H m hm)⟩
theorem vacuum_weyl_limit (A:ℝ)(f g:ℝ→ℝ)(lf lg:ℝ≥0)(F:LipschitzWith lf f)(G:LipschitzWith lg g):
 let X:=fun m=>unitComb f m*unitArea g
 let Y:=fun m=>unitArea f*unitComb g m
 Tendsto (fun m=>2*A*(X m-Y m)) atTop (𝓝 0) ∧
 Tendsto (fun m=>2*A*(X m+Y m)) atTop (𝓝 (4*A*unitArea f*unitArea g)):=by
 have a:=(comb_converges f lf F).mul_const (unitArea g)
 have b:=(comb_converges g lg G).const_mul (unitArea f)
 constructor
 · simpa using (a.sub b).const_mul (2*A)
 · convert (a.add b).const_mul (2*A) using 1 <;> ring
#print axioms test_distribution
#print axioms comb_error
#print axioms vacuum_weyl_limit
end LQG.Continuum.NullWaveIntegral
