import LQG.Geometry.ALVolumeSpectral

namespace LQG.Geometry.CFCGeometryEnergy
noncomputable section
open Matrix Finset Complex Unitary
open scoped ComplexConjugate
variable {m:Type} [Fintype m] [DecidableEq m]
open LQG.Geometry.ALFinite (Mat)

def energy (v:m→ℂ) : ℝ := (star v ⬝ᵥv).re

theorem energy_unitary (U:Mat m) (hU:star U*U=1) (v:m→ℂ) : energy (U*ᵥv)=energy v := by
  unfold energy
  rw [star_mulVec,←dotProduct_mulVec,mulVec_mulVec,←Matrix.star_eq_conjTranspose,hU,one_mulVec]

theorem spectral_energy (A:Mat m) (hA:A.IsHermitian) (f:ℝ→ℝ) (v:m→ℂ) :
    energy (hA.cfc f*ᵥv)=∑ i:m,(f (hA.eigenvalues i))^2*normSq ((star (hA.eigenvectorUnitary:Mat m)*ᵥv) i) := by
  let U:Mat m:=hA.eigenvectorUnitary
  let z:=star U*ᵥv
  let D:Mat m:=diagonal (fun i=>(f (hA.eigenvalues i):ℂ))
  have hU : star U*U=1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hD : hA.cfc f=U*D*star U := by simp only [Matrix.IsHermitian.cfc,conjStarAlgAut_apply,Function.comp_apply,U,D];rfl
  rw [hD,←mulVec_mulVec,←mulVec_mulVec]
  change energy (U*ᵥ(D*ᵥz))=∑i,(f (hA.eigenvalues i))^2*normSq (z i)
  rw [energy_unitary U hU]
  unfold energy dotProduct
  change Complex.reAddGroupHom (∑ i, star (D *ᵥ z) i * (D *ᵥ z) i) = _
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  rw [Pi.star_apply]
  change (star ((diagonal (fun i=>(f (hA.eigenvalues i):ℂ))*ᵥz) i)*((diagonal (fun i=>(f (hA.eigenvalues i):ℂ))*ᵥz) i)).re=_
  rw [mulVec_diagonal]
  change (conj ((f (hA.eigenvalues i):ℂ)*z i)*((f (hA.eigenvalues i):ℂ)*z i)).re=_
  rw [←normSq_eq_conj_mul_self,Complex.ofReal_re,map_mul,normSq_ofReal,pow_two]

theorem cfc_energy_mono (A:Mat m) (hA:A.IsHermitian) (f g:ℝ→ℝ) (v:m→ℂ)
    (h:∀x:ℝ,(f x)^2≤(g x)^2) : energy (hA.cfc f*ᵥv)≤ energy (hA.cfc g*ᵥv) := by
  rw [spectral_energy,spectral_energy]
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right (h _) (normSq_nonneg _)

theorem scalar_sqrt_error {c:ℝ} (hc:0<c) (x:ℝ) :
    (Real.sqrt |x|-Real.sqrt c)^2≤(x-c)^2/c := by
  let u:=Real.sqrt |x|
  let v:=Real.sqrt c
  have hu : 0≤ u := Real.sqrt_nonneg _
  have hv : 0≤ v := Real.sqrt_nonneg _
  have hu2 : u^2=|x| := Real.sq_sqrt (abs_nonneg x)
  have hv2 : v^2=c := Real.sq_sqrt hc.le
  have h1 : c≤(u+v)^2 := by rw [←hv2];nlinarith only [sq_nonneg u,mul_nonneg hu hv]
  change (u-v)^2≤(x-c)^2/c
  apply (le_div_iff₀ hc).mpr
  calc
    _ ≤ (u-v)^2*(u+v)^2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = (u^2-v^2)^2 := by ring
    _ = (|x|-c)^2 := by rw [hu2,hv2]
    _ ≤ _ := by
      by_cases hx:0≤ x
      · rw [abs_of_nonneg hx]
      · rw [abs_of_neg (lt_of_not_ge hx)]
        nlinarith only [mul_nonneg (neg_nonneg.mpr (lt_of_not_ge hx).le) hc.le]

theorem sqrt_cfc_energy_bound (A:Mat m) (hA:A.IsHermitian) {c:ℝ} (hc:0<c) (v:m→ℂ) :
    energy (hA.cfc (fun x=>Real.sqrt |x|-Real.sqrt c)*ᵥv)≤ energy (hA.cfc (fun x=>(x-c)/Real.sqrt c)*ᵥv) := by
  apply cfc_energy_mono
  intro x
  rw [div_pow,Real.sq_sqrt hc.le]
  exact scalar_sqrt_error hc x

#print axioms spectral_energy
#print axioms scalar_sqrt_error
#print axioms sqrt_cfc_energy_bound
end
end LQG.Geometry.CFCGeometryEnergy
