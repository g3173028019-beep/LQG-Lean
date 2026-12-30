import LQG.Continuum.HanTwoSliceSpectralFloor
/-! Avoid an exponentially inefficient rank/counting argument: the
second moment divided by the nuclear norm already bounds the spectral
radius from below, uniformly over the size of the Gram representation. -/
noncomputable section
open Finset MeasureTheory Filter
namespace LQG.Continuum.HanReflect
theorem absolute_spectral_floor {J:Type*}[Fintype J](x:J→ℝ){R U:ℝ}(p:0≤R)(bound:∀j,|x j|≤R)(nuclear:(∑j,|x j|)≤U):
 (∑j,x j^2)≤R*U:=by
  calc _≤∑j,R*|x j|:=by
         apply Finset.sum_le_sum;intro j _;rw [←sq_abs,sq];exact mul_le_mul_of_nonneg_right (bound j) (abs_nonneg _)
       _=R*(∑j,|x j|):=by rw [Finset.mul_sum]
       _≤_:=mul_le_mul_of_nonneg_left nuclear p
theorem compare_spectral_edges {J:Type*}[Fintype J](x:J→ℝ){m:ℕ}{R U K L r s:ℝ}
 (R0:0≤R)(u:0≤U)(k:0≤K)(lp:0<L)(rp:0<r)(sp:0<s)
 (bd:∀j,|x j|≤R)(nuc:(∑j,|x j|)≤U)(floor:L*s^m≤∑j,x j^2)
 (neg:∑j,max 0 (-x j)≤K*r^m)(i:J):
 max 0 (-x i)≤((K*U/L)*(r/s)^m)*R:=by
  have N:=absolute_spectral_floor x R0 bd nuc
  have h:=floor.trans N
  have f:=Finset.single_le_sum (s:=univ) (f:=fun j=>max 0 (-x j)) (fun j _=>le_max_left _ _) (mem_univ i)
  apply (f.trans neg).trans
  have a:0≤K/L*(r/s)^m:=mul_nonneg (div_nonneg k lp.le) (pow_nonneg (div_nonneg rp.le sp.le) _)
  calc K*r^m=K/L*(r/s)^m*(L*s^m):=by rw [div_pow];field_simp [lp.ne',sp.ne'] <;>ring
       _≤ K/L*(r/s)^m*(R*U):=mul_le_mul_of_nonneg_left h a
       _=_:=by ring
#print axioms absolute_spectral_floor
#print axioms compare_spectral_edges
end LQG.Continuum.HanReflect
