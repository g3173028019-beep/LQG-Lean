import LQG.Geometry.SpinCoherentProduct
import Mathlib.Analysis.SpecificLimits.Basic

namespace LQG.Geometry.SpinCoherentFluctuations
noncomputable section
open Matrix Finset Filter
open scoped Topology
open LQG.Kinematics.Graph.SpinDiff
open LQG.Geometry.SpinCoherentProduct

theorem half_herm (c:Cartesian) : (half c)ᴴ=half c := by
  cases c <;> ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [half,Matrix.conjTranspose_apply,Complex.div_re,Complex.div_im,Complex.normSq_apply]

theorem half_square (c:Cartesian) : half c*half c=(1/4:ℂ) • (1:Two) := by
  cases c <;> ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [half,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,Complex.mul_re,Complex.mul_im,
      Complex.div_re,Complex.div_im,Complex.normSq_apply]

theorem mean_conj (u:Fin 2→ℂ) (a:Two) (h:aᴴ=a) : star (mean u a)=mean u a := by
  unfold mean
  calc
    _ = star (a*ᵥu) ⬝ᵥu := (star_dotProduct (a*ᵥu) u).symm
    _ = star u ⬝ᵥ(aᴴ*ᵥu) := by rw [star_mulVec,←dotProduct_mulVec]
    _ = _ := by rw [h]

def μ (u:Fin 2→ℂ) (c:Cartesian) : ℝ := (mean u (half c)).re

theorem μ_cast (u:Fin 2→ℂ) (c:Cartesian) : (μ u c:ℂ)=mean u (half c) :=
  Complex.conj_eq_iff_re.mp (mean_conj u (half c) (half_herm c))

theorem mean_half_sq (u:Fin 2→ℂ) (hu:star u ⬝ᵥu=1) (c:Cartesian) : mean u (half c*half c)=1/4 := by
  rw [half_square]
  simp only [mean,smul_mulVec,one_mulVec,dotProduct_smul,hu,smul_eq_mul,mul_one]

theorem bloch_identity (u:Fin 2→ℂ) :
    4*((μ u .x)^2+(μ u .y)^2+(μ u .z)^2)=((star u ⬝ᵥu).re)^2 := by
  norm_num [μ,mean,half,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im,
    Complex.div_re,Complex.div_im,Complex.normSq_apply,Complex.star_def] <;> ring

theorem unit_bloch (u:Fin 2→ℂ) (hu:star u ⬝ᵥu=1) :
    (μ u .x)^2+(μ u .y)^2+(μ u .z)^2=1/4 := by
  have h:=bloch_identity u
  rw [hu] at h
  norm_num at h
  linarith

def expJ (n:ℕ) (u:Fin 2→ℂ) (c:Cartesian) : ℂ := star (coherent n u) ⬝ᵥ (J n c*ᵥcoherent n u)
def expJ2 (n:ℕ) (u:Fin 2→ℂ) (c:Cartesian) : ℂ := star (coherent n u) ⬝ᵥ ((J n c*J n c)*ᵥcoherent n u)
def variance (n:ℕ) (u:Fin 2→ℂ) (c:Cartesian) : ℝ := (expJ2 n u c-(expJ n u c)^2).re

theorem expJ_exact (n:ℕ) (u:Fin 2→ℂ) (hu:star u ⬝ᵥu=1) (c:Cartesian) : expJ n u c=(n:ℂ)*(μ u c:ℂ) := by
  simpa only [expJ,LQG.Kinematics.Graph.SpinDiff.J,μ_cast] using coherent_mean n u hu (half c)

theorem expJ2_exact (n:ℕ) (u:Fin 2→ℂ) (hu:star u ⬝ᵥu=1) (c:Cartesian) :
    expJ2 n u c=(n:ℂ)*(1/4)+((n:ℂ)^2-n)*(μ u c:ℂ)^2 := by
  simpa only [expJ2,LQG.Kinematics.Graph.SpinDiff.J,μ_cast,mean_half_sq u hu c] using coherent_second n u hu (half c)

theorem variance_exact (n:ℕ) (u:Fin 2→ℂ) (hu:star u ⬝ᵥu=1) (c:Cartesian) :
    variance n u c=(n:ℝ)*(1/4-(μ u c)^2) := by
  rw [variance,expJ_exact n u hu c,expJ2_exact n u hu c]
  have h : (n:ℂ)*(1/4)+((n:ℂ)^2-n)*(μ u c:ℂ)^2-((n:ℂ)*(μ u c:ℂ))^2=
      (((n:ℝ)*(1/4-(μ u c)^2):ℝ):ℂ) := by push_cast;ring
  rw [h,Complex.ofReal_re]

def meanSq (n:ℕ) (u:Fin 2→ℂ) : ℝ := (expJ n u .x).re^2+(expJ n u .y).re^2+(expJ n u .z).re^2
def totalVar (n:ℕ) (u:Fin 2→ℂ) : ℝ := variance n u .x+variance n u .y+variance n u .z

theorem meanSq_exact (n:ℕ) (u:Fin 2→ℂ) (hu:star u ⬝ᵥu=1) : meanSq n u=(n/2:ℝ)^2 := by
  unfold meanSq
  simp only [expJ_exact n u hu,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  calc
    _ = (n:ℝ)^2*((μ u .x)^2+(μ u .y)^2+(μ u .z)^2) := by ring
    _ = _ := by rw [unit_bloch u hu];ring

theorem totalVar_exact (n:ℕ) (u:Fin 2→ℂ) (hu:star u ⬝ᵥu=1) : totalVar n u=(n:ℝ)/2 := by
  unfold totalVar
  simp only [variance_exact n u hu]
  calc
    _ = (n:ℝ)*(3/4-((μ u .x)^2+(μ u .y)^2+(μ u .z)^2)) := by ring
    _ = _ := by rw [unit_bloch u hu];ring

def relativeVariance (n:ℕ) (u:Fin 2→ℂ) := totalVar n u/meanSq n u

theorem relative_exact (n:ℕ) (u:Fin 2→ℂ) (hu:star u ⬝ᵥu=1) : relativeVariance n u=2/(n:ℝ) := by
  rw [relativeVariance,totalVar_exact n u hu,meanSq_exact n u hu]
  by_cases hn:n=0
  · subst n;norm_num
  · have hn' : (n:ℝ)≠0 := by exact_mod_cast hn
    field_simp [hn'] <;> ring

theorem genuine_limit (u:Fin 2→ℂ) (hu:star u ⬝ᵥu=1) : Tendsto (fun n:ℕ=>relativeVariance n u) atTop (𝓝 0) := by
  simp_rw [relative_exact _ u hu]
  exact tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)

#print axioms bloch_identity
#print axioms variance_exact
#print axioms meanSq_exact
#print axioms totalVar_exact
#print axioms genuine_limit
end
end LQG.Geometry.SpinCoherentFluctuations
