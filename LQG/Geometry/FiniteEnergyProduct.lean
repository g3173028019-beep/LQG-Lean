import LQG.Geometry.CoherentSqrtGeometryLimit
import LQG.Geometry.CoherentLowVolumeTail

namespace LQG.Geometry.FiniteEnergyProduct
noncomputable section
open Matrix Finset Complex
open LQG.Geometry.ALFinite (Mat)
open LQG.Geometry.CFCGeometryEnergy (energy)
open LQG.Geometry.CoherentSqrtGeometryLimit (real_smul_energy)

variable {m:Type} [Fintype m] [DecidableEq m]

theorem energy_sum (v:m→ℂ) : energy v=∑i,normSq (v i) := by
  unfold energy dotProduct
  change Complex.reAddGroupHom (∑i,star (v i)*v i)=_
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  change (star (v i)*v i).re=normSq (v i)
  change ((starRingEnd ℂ) (v i) * v i).re=normSq (v i)
  rw [←normSq_eq_conj_mul_self,Complex.ofReal_re]

theorem complex_add_bound (z w:ℂ) : normSq (z+w)≤2*(normSq z+normSq w) := by
  simp only [normSq_apply,Complex.add_re,Complex.add_im]
  nlinarith only [sq_nonneg (z.re-w.re),sq_nonneg (z.im-w.im)]

theorem energy_add_bound (v w:m→ℂ) : energy (v+w)≤2*(energy v+energy w) := by
  rw [energy_sum,energy_sum,energy_sum,←Finset.sum_add_distrib,Finset.mul_sum]
  exact sum_le_sum (fun i _=>complex_add_bound (v i) (w i))

def centered (A:Mat m) (a:ℝ) (v:m→ℂ) := A*ᵥv-a •v

theorem product_centered (A B:Mat m) (a b:ℝ) (v:m→ℂ) : centered (A*B) (a*b) v=A*ᵥ(centered B b v)+b •centered A a v := by
  unfold centered
  rw [←mulVec_mulVec,Matrix.mulVec_sub,Matrix.mulVec_smul,smul_sub,smul_smul,mul_comm b a]
  abel

theorem product_energy_bound (A B:Mat m) (a b M:ℝ) (v:m→ℂ) (hA:∀w:m→ℂ,energy (A*ᵥw)≤M*energy w) :
    energy (centered (A*B) (a*b) v)≤2*(M*energy (centered B b v)+b^2*energy (centered A a v)) := by
  rw [product_centered]
  calc
    _ ≤ 2*(energy (A*ᵥ(centered B b v))+energy (b •centered A a v)) := energy_add_bound _ _
    _ ≤ _ := by rw [real_smul_energy];exact mul_le_mul_of_nonneg_left (add_le_add_left (hA _) _) (by norm_num)

#print axioms energy_sum
#print axioms product_energy_bound
end
end LQG.Geometry.FiniteEnergyProduct
