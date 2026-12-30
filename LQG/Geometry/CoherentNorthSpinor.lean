import LQG.Geometry.CoherentGaussianChart
import LQG.Kinematics.SpinAxis

/-! The Gaussian chart is not a free polynomial ansatz: this is the unitary
spinor matrix of the SU(2) northern hemisphere, with its actual diagonal
coherent overlaps. For an integral multiple of each spin label the symmetric
tensor's diagonal coefficient is the corresponding product of powers. -/
namespace LQG.Geometry.CoherentNorthSpinor
noncomputable section
open Complex Matrix Finset Filter
open scoped Topology ComplexConjugate
open LQG.Kinematics.Graph (SU2)
open LQG.Kinematics.Graph.SpinAxis (pairMat pair_mem)
open LQG.Geometry.CoherentGaussianChart (scale weighted_chart_gaussian)
abbrev Ray := Fin 2→ℂ
abbrev V := Fin 3→ℝ

def sq (x:V) : ℝ := x 0^2+x 1^2+x 2^2
def projection (x:V) (u:Ray) : ℝ :=
  x 0*(2*(conj (u 0)*u 1).re)+x 1*(2*(conj (u 0)*u 1).im)+
  x 2*(normSq (u 0)-normSq (u 1))
def denom (x:V) (s:ℝ) := Real.sqrt (1+s^2*sq x)
theorem sq_nonnegative (x:V) : 0≤sq x := by unfold sq;positivity
theorem denom_pos (x:V) (s:ℝ) : 0<denom x s :=
  Real.sqrt_pos.mpr (by positivity [sq_nonnegative x])

def northA (x:V) (s:ℝ) : ℂ := (⟨1,s*x 2⟩:ℂ)/(denom x s:ℂ)
def northB (x:V) (s:ℝ) : ℂ := (⟨s*x 1,s*x 0⟩:ℂ)/(denom x s:ℂ)

theorem north_unit (x:V) (s:ℝ) : normSq (northA x s)+normSq (northB x s)=1 := by
  have h:(denom x s)^2=1+s^2*sq x := Real.sq_sqrt (by positivity [sq_nonnegative x])
  simp only [northA,northB,normSq_div,normSq_ofReal,←sq,←add_div]
  rw [div_eq_one_iff_eq (pow_ne_zero _ (denom_pos _ _).ne'),h]
  simp [sq,normSq_apply] <;> ring

def north (x:V) (s:ℝ) : SU2 := ⟨pairMat (northA x s) (northB x s),pair_mem _ _ (north_unit x s)⟩
def overlap (u:Ray) (g:SU2) : ℂ := star u ⬝ᵥ(g.val*ᵥu)

theorem overlap_north (u:Ray) (hu:normSq (u 0)+normSq (u 1)=1) (x:V) (s:ℝ) :
    overlap u (north x s)=(1+(s:ℂ)*(I*(projection x u:ℂ)))/(denom x s:ℂ) := by
  simp only [normSq_apply] at hu
  have hp:denom x s≠0 := (denom_pos x s).ne'
  apply Complex.ext
  · simp [overlap,north,pairMat,northA,northB,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
        Complex.star_def,Complex.mul_re,Complex.mul_im]
    field_simp [hp]
    <;> linear_combination hu
  · simp [overlap,north,pairMat,northA,northB,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
        Complex.star_def,Complex.mul_re,Complex.mul_im,projection,normSq_apply]
    field_simp [hp] <;> ring

def chartScale (n:ℕ) : ℝ := (Real.sqrt (n:ℝ))⁻¹

theorem actual_denom (x:V) (n:ℕ) :
    denom x (chartScale n)=Real.sqrt (1+sq x/(n:ℝ)) := by
  rw [denom,chartScale,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _),div_eq_mul_inv,mul_comm _ (sq x)]

variable {ι:Type} [Fintype ι]

/-- Equal or heterogeneous spins; the directional closure condition follows
from SU(2) Gauss closure, but is the minimally necessary hypothesis on one
selected direction. -/
theorem spinor_gaussian (m:ι→ℕ) (u:ι→Ray)
    (hu:∀i,normSq (u i 0)+normSq (u i 1)=1) (x:V)
    (hc:(∑i,(m i:ℝ)*projection x (u i))=0) :
    Tendsto (fun n:ℕ=>∏i,(overlap (u i) (north x (chartScale n)))^(m i*n))
      atTop (𝓝 ((Real.exp (-(∑i,(m i:ℝ)*(sq x-(projection x (u i))^2))/2):ℝ):ℂ)) := by
  apply (weighted_chart_gaussian m (fun i=>projection x (u i)) (sq x) (sq_nonnegative x) hc).congr'
  filter_upwards [] with n
  simp_rw [fun i=>overlap_north (u i) (hu i) x (chartScale n),actual_denom,pow_mul,←Finset.prod_pow,div_pow]
  simp only [Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,scale,chartScale]

#print axioms north_unit
#print axioms overlap_north
#print axioms spinor_gaussian
end
end LQG.Geometry.CoherentNorthSpinor
