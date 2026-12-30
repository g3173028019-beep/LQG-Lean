import LQG.Geometry.CoherentScaledWedge
import LQG.Geometry.CoherentAngleShapeLimit
import LQG.Geometry.CoherentLowVolumeTail

namespace LQG.Geometry.CoherentWedgeConcentration
noncomputable section
open Matrix Finset Complex Filter
open scoped Topology MatrixOrder ComplexOrder
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.AngleMatrix (c c_pos cosine cosine_herm cosine_spectrum)
open LQG.Geometry.CoherentAngleClosure (spin spin_eq)
open LQG.Geometry.CoherentCosineShapeLimit (gram cosineCentered cosine_shape_limit scaling scaling_limit_real)
open LQG.Geometry.CoherentAngleShapeLimit (gram_interior)
open LQG.Geometry.CoherentAreaScale (normalized normalized_unit)
open LQG.Geometry.CFCGeometryEnergy
open LQG.Geometry.CoherentLowVolumeTail (centered_cfc energy_nonneg)
open LQG.Geometry.CoherentScaledWedge

def classicalWedge (i j:Fin 4) : ℝ := 1-(gram i j)^2

theorem scalar_error (n:ℕ) (x a:ℝ) (hx₁:-1≤x) (hx₂:x≤1) (ha₁:-1≤a) (ha₂:a≤1) : (wedgePoly n x-(1-a^2))^2≤8*(x-a)^2+2*((c n)⁻¹)^2 := by
  have hx:|x|≤1:=abs_le.mpr ⟨hx₁,hx₂⟩
  have hx2:x^2≤1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hs:|x+a|≤2:=abs_le.mpr ⟨by linarith,by linarith⟩
  have hs2:(x+a)^2≤4 := by have h:=pow_le_pow_left₀ (abs_nonneg (x+a)) hs 2;rw [sq_abs] at h;norm_num at h;exact h
  have hP:=mul_le_mul_of_nonneg_right hs2 (sq_nonneg (x-a))
  have h1:(a^2-x^2)^2≤4*(x-a)^2 := by nlinarith only [hP]
  have h2:(((c n)⁻¹)*x)^2≤((c n)⁻¹)^2 := by rw [mul_pow];simpa only [mul_one] using mul_le_mul_of_nonneg_left hx2 (sq_nonneg ((c n)⁻¹))
  unfold wedgePoly
  nlinarith only [h1,h2,sq_nonneg ((a^2-x^2)+(c n)⁻¹*x)]

theorem scalar_uniform (n:ℕ) (hn:2≤n) (x:ℝ) (hL:-1≤x) (hR:x≤1) : (wedgePoly n x)^2≤4 := by
  have hN:(2:ℝ)≤n := by exact_mod_cast hn
  have hc:1≤c n := by unfold c;nlinarith only [hN,sq_nonneg ((n:ℝ)-2)]
  have hr:0≤(c n)⁻¹:=inv_nonneg.mpr (by linarith)
  have hr1:(c n)⁻¹≤1 := by simpa [one_div] using div_le_div₀ (by norm_num:(0:ℝ)≤1) (le_refl (1:ℝ)) (by norm_num:0<(1:ℝ)) hc
  have hx:|x|≤1 := abs_le.mpr ⟨hL,hR⟩
  have hx2:x^2≤1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have h1:=mul_le_mul_of_nonneg_left hL hr
  have h2:=mul_le_mul_of_nonneg_left hR hr
  have hf:|wedgePoly n x|≤2 := by apply abs_le.mpr;unfold wedgePoly;constructor <;> nlinarith only [hx2,sq_nonneg x,h1,h2,hr1]
  have h:=pow_le_pow_left₀ (abs_nonneg _) hf 2
  rw [sq_abs] at h
  norm_num at h
  exact h

variable {m:Type} [Fintype m] [DecidableEq m]

theorem weights_energy (A:Mat m) (hA:A.IsHermitian) (v:m→ℂ) : (∑i:m,normSq ((star (hA.eigenvectorUnitary:Mat m)*ᵥv) i))=energy v := by
  have h1 : hA.cfc (fun _:ℝ=>1)*ᵥv=v := by rw [←hA.cfc_eq,cfc_const 1 A hA.isSelfAdjoint,Algebra.algebraMap_eq_smul_one,one_smul,one_mulVec]
  have h:=spectral_energy A hA (fun _:ℝ=>1) v
  rw [h1] at h
  simpa only [one_pow,one_mul] using h.symm

theorem shift_function (A:Mat m) (hA:A.IsHermitian) (f:ℝ→ℝ) (hf:Continuous f) (r:ℝ) (v:m→ℂ) : hA.cfc (fun x=>f x-r)*ᵥv=cfc f A*ᵥv-(r:ℂ) •v := by
  rw [←hA.cfc_eq,cfc_sub _ _ A hf.continuousOn continuousOn_const,cfc_const r A hA.isSelfAdjoint,Algebra.algebraMap_eq_smul_one,sub_mulVec,smul_mulVec,one_mulVec]
  rfl

theorem wedge_uniform (n:ℕ) (hn:2≤n) (i j:Fin 4) (hij:i≠j) (v:SpinBasis (spin n)→ℂ) : energy (scaledWedge n i j*ᵥv)≤4*energy v := by
  let A:=cosine (spin n) i j
  have hA:A.IsHermitian:=cosine_herm _ _ _ hij
  have hp(k:Fin 4):0<spin n k:=by rw [spin_eq];omega
  rw [wedge_cfc n (by omega) i j hij,hA.cfc_eq,spectral_energy,←weights_energy A hA v,Finset.mul_sum]
  apply sum_le_sum
  intro k _
  obtain ⟨hL,hR⟩:=cosine_spectrum (spin n) i j hij (hp i) (hp j) (hA.eigenvalues k) (hA.eigenvalues_mem_spectrum_real k)
  exact mul_le_mul_of_nonneg_right (scalar_uniform n hn _ hL hR) (normSq_nonneg _)

def wedgeCentered (n:ℕ) (i j:Fin 4) := scaledWedge n i j*ᵥnormalized n-(classicalWedge i j:ℂ) •normalized n

theorem wedge_centered_bound (n:ℕ) (hn:0<n) (i j:Fin 4) (hij:i≠j) : energy (wedgeCentered n i j)≤8*energy (cosineCentered n i j)+2*((c n)⁻¹)^2 := by
  let A:=cosine (spin n) i j
  let a:=gram i j
  let v:=normalized n
  have hA:A.IsHermitian:=cosine_herm _ _ _ hij
  have hp(k:Fin 4):0<spin n k:=by rw [spin_eq];exact hn
  obtain ⟨ha₁,ha₂⟩:=gram_interior i j hij
  have hW:wedgeCentered n i j=hA.cfc (fun x=>wedgePoly n x-(1-a^2))*ᵥv := by
    unfold wedgeCentered classicalWedge
    rw [wedge_cfc n hn i j hij]
    exact (shift_function A hA (wedgePoly n) (by unfold wedgePoly;fun_prop) (1-a^2) v).symm
  have hC:cosineCentered n i j=hA.cfc (fun x=>x-a)*ᵥv := (centered_cfc A hA a v).symm
  let w(k:SpinBasis (spin n)) := normSq ((star (hA.eigenvectorUnitary:Mat (SpinBasis (spin n)))*ᵥv) k)
  have hw:(∑k,w k)=1 := by rw [show (∑k,w k)=energy v from weights_energy A hA v];unfold energy v;rw [normalized_unit,Complex.one_re]
  rw [hW,hC,spectral_energy,spectral_energy]
  change (∑k,(wedgePoly n (hA.eigenvalues k)-(1-a^2))^2*w k)≤8*(∑k,(hA.eigenvalues k-a)^2*w k)+2*((c n)⁻¹)^2
  calc
    _≤∑k,(8*(hA.eigenvalues k-a)^2+2*((c n)⁻¹)^2)*w k := by
      apply sum_le_sum;intro k _
      obtain ⟨hL,hR⟩:=cosine_spectrum (spin n) i j hij (hp i) (hp j) (hA.eigenvalues k) (hA.eigenvalues_mem_spectrum_real k)
      exact mul_le_mul_of_nonneg_right (scalar_error n _ a hL hR ha₁.le ha₂.le) (normSq_nonneg _)
    _=_ := by simp only [add_mul,sum_add_distrib,mul_assoc,←Finset.mul_sum,hw,mul_one]

theorem c_inv_limit : Tendsto (fun n:ℕ=>(c (n+2))⁻¹) atTop (𝓝 0) := by
  have h (n:ℕ) : (c (n+2))⁻¹=scaling (n+2)*(((n+2:ℕ):ℝ)⁻¹)^2 := by
    unfold scaling
    have hn:((n+2:ℕ):ℝ)≠0:=by positivity
    have hc: c (n+2)≠0:=(c_pos _ (by omega)).ne'
    field_simp [hn,hc] <;> ring
  have hn : Tendsto (fun n:ℕ=>((n+2:ℕ):ℝ)⁻¹) atTop (𝓝 0) := by simpa only [Function.comp_def,one_div] using (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp (tendsto_add_atTop_nat 2)
  simp_rw [h]
  simpa only [zero_pow (by decide:2≠0),mul_zero] using scaling_limit_real.mul (hn.pow 2)

theorem wedge_limit (i j:Fin 4) (hij:i≠j) : Tendsto (fun n:ℕ=>energy (wedgeCentered (n+2) i j)) atTop (𝓝 0) := by
  apply squeeze_zero (fun n=>energy_nonneg _) (fun n=>wedge_centered_bound _ (by omega) _ _ hij)
  simpa only [zero_pow (by decide:2≠0),mul_zero,add_zero] using ((cosine_shape_limit i j hij).const_mul 8).add ((c_inv_limit.pow 2).const_mul 2)

#print axioms wedge_uniform
#print axioms wedge_limit
end
end LQG.Geometry.CoherentWedgeConcentration
