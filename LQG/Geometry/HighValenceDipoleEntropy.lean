import LQG.Geometry.HighValenceDipoleDensity

namespace LQG.Geometry.HighValenceDipoleEntropy
noncomputable section
open Matrix Complex WithLp
open scoped MatrixOrder ComplexOrder
open LQG.Geometry.ALFinite
open LQG.Geometry.HighValenceDipoleState (B rank)
open LQG.Geometry.HighValenceDipoleDensity
variable {ι:Type} [Fintype ι] [DecidableEq ι]

theorem density_spectrum (n:ι→ℕ) (x:ℝ) (hx:x∈spectrum ℝ (density n)) : x=0 ∨ x=(rank n:ℝ)⁻¹ := by
  have hA:(density n).IsHermitian := (density_nonneg n).posSemidef.isHermitian
  rw [hA.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i,rfl⟩:=hx
  let v:B n→ℂ := ⇑(hA.eigenvectorBasis i)
  have hv:v≠0 := (ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero i)
  have he:density n*ᵥv=(hA.eigenvalues i:ℂ) •v := hA.mulVec_eigenvectorBasis i
  have hh:=congrArg (fun M:Mat (B n)=>M*ᵥv) (density_square n)
  rw [←mulVec_mulVec,he,Matrix.mulVec_smul,he,smul_smul,smul_mulVec,he] at hh
  change ((hA.eigenvalues i:ℂ)*(hA.eigenvalues i:ℂ)) •v=(((rank n:ℝ)⁻¹:ℝ):ℂ) • ((hA.eigenvalues i:ℂ) •v) at hh
  rw [smul_smul] at hh
  have hsc := smul_left_injective ℂ hv hh
  change (hA.eigenvalues i:ℂ)*(hA.eigenvalues i:ℂ)=(((rank n:ℝ)⁻¹:ℝ):ℂ)*(hA.eigenvalues i:ℂ) at hsc
  have hR:hA.eigenvalues i*hA.eigenvalues i=(rank n:ℝ)⁻¹*hA.eigenvalues i := by exact_mod_cast hsc
  have h0:hA.eigenvalues i*(hA.eigenvalues i-(rank n:ℝ)⁻¹)=0 := by nlinarith only [hR]
  rcases mul_eq_zero.mp h0 with hz|hz
  · exact Or.inl hz
  · exact Or.inr (sub_eq_zero.mp hz)

def entropy (n:ι→ℕ) : ℝ := (cfc (fun x:ℝ=>-x*Real.log x) (density n)).trace.re

theorem entropy_operator (n:ι→ℕ) : cfc (fun x:ℝ=>-x*Real.log x) (density n)=(Real.log (rank n:ℝ):ℝ) •density n := by
  have hA:(density n).IsHermitian:=(density_nonneg n).posSemidef.isHermitian
  calc
    _=cfc (fun x:ℝ=>Real.log (rank n:ℝ)*x) (density n) := by
      apply cfc_congr
      intro x hx
      rcases density_spectrum n x hx with rfl|rfl
      · simp
      · dsimp only; rw [Real.log_inv]; ring
    _=_ := by rw [cfc_const_mul _ _ (density n) (by fun_prop),cfc_id' ℝ (density n) hA.isSelfAdjoint]

theorem entropy_exact (n:ι→ℕ) (hr:0<rank n) : entropy n=Real.log (rank n:ℝ) := by
  unfold entropy
  rw [entropy_operator,Matrix.trace_smul,density_trace n hr,RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_eq_mul,mul_one]
  rfl

#print axioms density_spectrum
#print axioms entropy_exact
end
end LQG.Geometry.HighValenceDipoleEntropy
