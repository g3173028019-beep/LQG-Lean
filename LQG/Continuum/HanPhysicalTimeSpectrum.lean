import LQG.Continuum.HanClosedMatrixPaths
import LQG.Continuum.HanMicroscopicTransferMatrix
import Mathlib.Analysis.Matrix.Spectrum
/-! At fixed spatial volume and area cutoff, the true microscopic signed
partition for every physical positive time period equals a finite real
power sum with the **same** Hermitian transfer spectrum. Odd periods are
retained. No radial regulator, sign replacement, positivity of every
one-step eigenvalue, or continuum limit is asserted. -/
noncomputable section
open Matrix Unitary Complex MeasureTheory Finset
namespace LQG.Continuum.HanReflect
open CubeStar HanPolar
theorem hermitian_power_trace {J:Type*}[Fintype J][DecidableEq J]{H:Matrix J J ℂ}(h:H.IsHermitian)(m:ℕ):
 (H^m).trace=((∑i,(h.eigenvalues i)^m:ℝ):ℂ):=by
  conv_lhs=>rw [h.spectral_theorem,←map_pow,conjStarAlgAut_apply,trace_mul_cycle,coe_star_mul_self,one_mul,Matrix.diagonal_pow,Matrix.trace_diagonal]
  simp [Function.comp_apply]
variable {S:Type*}[Fintype S][AddCommGroup S]
def partitionAt (D:Fin 3→S)(A:ℕ)(l g:ℝ)(N:ℕ)(h:0<N):ℂ:=by
  letI : NeZero N:=⟨h.ne'⟩
  exact ∫Z,fullModel (directions D (1:ZMod N)) A l g Z ∂siteMeasure (S×ZMod N)
theorem thermal_trace (D:Fin 3→S){A:ℕ}(ha:3≤A){l:ℝ}(p:0<l)(g:ℝ)(F:Features (seam D A l g false))(n:ℕ):
 partitionAt D A l g (n+1) (by omega)=((transferMatrix D F)^(n+1)).trace:=
 (trace_network D (1:ZMod (n+1)) ha p g F).trans (cyclic_matrix_trace _ n)
theorem finite_time_spectrum (D:Fin 3→S){A:ℕ}(ha:3≤A){l:ℝ}(p:0<l)(g:ℝ):
 ∃d:ℕ,∃s:Fin d→ℝ,∀(N:ℕ)(h:0<N),partitionAt D A l g N h=((∑i,s i^N:ℝ):ℂ):=by
  obtain ⟨F⟩:=make_features (seam_PD D ha p g false)
  let H:=transferMatrix D F
  have self:H.IsHermitian:=transfer_hermitian D ha p g F
  refine ⟨F.size,self.eigenvalues,?_⟩;intro N h;obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero h.ne'
  exact (thermal_trace D ha p g F n).trans (hermitian_power_trace self (n+1))
theorem signed_moment_inequality (D:Fin 3→S){A:ℕ}(ha:3≤A){l:ℝ}(p:0<l)(g:ℝ){a b:ℕ}(u:0<a)(v:0<b):
 (partitionAt D A l g (a+b) (by omega)).re^2≤(partitionAt D A l g (2*a) (by omega)).re*(partitionAt D A l g (2*b) (by omega)).re:=by
  obtain ⟨d,s,H⟩:=finite_time_spectrum D ha p g
  simp only [H,Complex.ofReal_re,pow_add]
  simpa only [←pow_mul,Nat.mul_comm a 2,Nat.mul_comm b 2] using sum_mul_sq_le_sq_mul_sq (s:=univ) (fun i:Fin d=>s i^a) (fun i=>s i^b)
#print axioms finite_time_spectrum
#print axioms signed_moment_inequality
end LQG.Continuum.HanReflect
