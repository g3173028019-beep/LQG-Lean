import LQG.Continuum.HanPhysicalBulkNormalization
/-! Eq.(29): a local positive factor per lattice site shifts the
pressure by its logarithm and cancels EXACTLY from each normalized
box, not only from an asymptotic expansion. The factor here is
computed from the original seven H³ integrations and six (unnormalized)
Lorentzian face sums, not postulated. -/
noncomputable section
open Real MeasureTheory Finset
open scoped NNReal
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar
def siteFactor (c:ℝ≥0)(l:ℝ)(A:ℕ):ℝ:=(c:ℝ)^7*faceUnit l A^6
def signedBox {V:Type*}[Fintype V][AddCommGroup V](δ:Axis→V)(A:ℕ)(l g:ℝ):ℝ:=
 (∫Y,model δ A l g Y ∂originalMeasure V).re
def rawBox {V:Type*}[Fintype V][AddCommGroup V](δ:Axis→V)(A:ℕ)(l g:ℝ)(c:ℝ≥0):ℝ:=
 (∫Y,rawModel δ A l g Y ∂changedPolar V c).re
theorem raw_box {V:Type*}[Fintype V][AddCommGroup V](δ:Axis→V){A:ℕ}(a:3≤A){l:ℝ}(p:0<l)(g:ℝ)(c:ℝ≥0):
 rawBox δ A l g c=siteFactor c l A^Fintype.card V*signedBox δ A l g:=by
  unfold rawBox signedBox;rw [microscopic_factors δ a p g c]
  simp only [siteFactor,←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.re_ofReal_mul]
def compensated (pressure:ℝ)(cells:ℕ)(z:ℝ):ℝ:=Real.exp (-pressure*(cells:ℝ))*z
theorem compensate (p:ℝ)(v:ℕ){s:ℝ}(sp:0<s)(z:ℝ):
 compensated (p+Real.log s) v (s^v*z)=compensated p v z:=by
  unfold compensated
  have e:s^v=Real.exp ((v:ℝ)*Real.log s):=by rw [Real.exp_natCast_mul,Real.exp_log sp]
  rw [e,←mul_assoc,←Real.exp_add];congr 2;ring
theorem original_compensated_box {V:Type*}[Fintype V][AddCommGroup V](δ:Axis→V){A:ℕ}(a:3≤A){l:ℝ}(p:0<l)(g:ℝ){c:ℝ≥0}(cp:0<c)(P:ℝ):
 compensated (P+Real.log (siteFactor c l A)) (Fintype.card V) (rawBox δ A l g c)=
 compensated P (Fintype.card V) (signedBox δ A l g):=by
  rw [raw_box δ a p]
  have s:0<siteFactor c l A:=mul_pos (pow_pos (show (0:ℝ)<c from cp) _) (pow_pos (HanFace.positive_partition p a) _)
  exact compensate P _ s _
theorem shift_pressure_density (v:ℕ)(hv:0<v){s z:ℝ}(sp:0<s)(zp:0<z):
 Real.log (s^v*z)/(v:ℝ)=Real.log s+Real.log z/(v:ℝ):=by
  have hn:(v:ℝ)≠0:=by exact_mod_cast hv.ne'
  rw [Real.log_mul (pow_pos sp _).ne' zp.ne',Real.log_pow];field_simp
theorem physical_even_volume (n:ℕ):Fintype.card (NBox (2*n+1))=(2*n+2)^4:=by
  simp [NBox,CubeStar.Torus,ZMod.card,show 2*n+1+1=2*n+2 by omega]
#print axioms original_compensated_box
#print axioms shift_pressure_density
end LQG.Continuum.HanBulk
