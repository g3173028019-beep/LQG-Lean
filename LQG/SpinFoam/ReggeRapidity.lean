import LQG.SpinFoam.ProjectivePropagator
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination

/-! The boost/Regge part of the critical action. Work in the source tetrahedron
frame: G=X_a⁻¹ X_b. The coherent alignment equation (20) and the independent
spinor-stationarity equation (21) are both explicit input. Their common phase
cancels in GG†; its eigenvalue fixes the unsigned Lorentzian dihedral rapidity.
See Barrett et al. §6.3, Eqs. (41)–(43). -/
namespace LQG.SpinFoam
open Complex Matrix
open scoped ComplexConjugate
noncomputable section
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ
def act (H : Mat2) (u : Spinor) : Spinor :=
  (H 0 0*u.1 + H 0 1*u.2, H 1 0*u.1 + H 1 1*u.2)

theorem act_scale (H : Mat2) (c : ℂ) (u : Spinor) :
    act H (scale c u) = scale c (act H u) := by
  apply Prod.ext <;> simp [act,scale] <;> ring

def boostGram (G : Frame) : Mat2 := G.val * G.val.conjTranspose
theorem boostGram_det (G : Frame) : (boostGram G).det = 1 := by
  rw [boostGram,det_mul,det_conjTranspose,G.property,star_one,mul_one]

theorem boostGram_action (G : Frame) (u : Spinor) :
    act (boostGram G) u = act G.val (transport G u) := by
  apply Prod.ext <;> simp [boostGram,act,transport,Matrix.mul_apply,Fin.sum_univ_two,conjTranspose_apply,
    Complex.star_def] <;> ring

theorem characteristic_at_spinor (H : Mat2) {u : Spinor} (hu : u ≠ (0,0)) (s : ℂ)
    (he : act H u = scale s u) : s^2 - H.trace*s + H.det = 0 := by
  have h₁ : H 0 0*u.1 + H 0 1*u.2 = s*u.1 := congrArg Prod.fst he
  have h₂ : H 1 0*u.1 + H 1 1*u.2 = s*u.2 := congrArg Prod.snd he
  rw [trace_fin_two, det_fin_two]
  by_cases hz : u.1 = 0
  · have hn : u.2 ≠ 0 := fun h => hu (Prod.ext hz h)
    apply Or.resolve_right _ hn
    apply eq_zero_or_eq_zero_of_mul_eq_zero
    linear_combination (H 0 0-s)*h₂ - H 1 0*h₁
  · apply Or.resolve_right _ hz
    apply eq_zero_or_eq_zero_of_mul_eq_zero
    linear_combination (H 1 1-s)*h₁ - H 0 1*h₂

/-- For the two future unit normals in the Hermitian-matrix realization,
the cosh of the unsigned relative rapidity is Re Tr(GG†)/2. -/
def unsignedRapidity (G : Frame) : ℝ :=
  Real.arcosh ((boostGram G).trace.re / 2)

theorem unsignedRapidity_of_eigen (G : Frame) {u : Spinor} (hu : u ≠ (0,0)) {r : ℝ}
    (hr : 0 < r) (he : act (boostGram G) u = scale (r : ℂ) u) :
    unsignedRapidity G = |Real.log r| := by
  have h := characteristic_at_spinor _ hu _ he
  rw [boostGram_det] at h
  have hn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have ht : (boostGram G).trace = (r:ℂ) + (r:ℂ)⁻¹ := by
    field_simp
    linear_combination -h
  have htR : (boostGram G).trace.re = r + r⁻¹ := by
    rw [ht, ← ofReal_inv, ← ofReal_add, ofReal_re]
  unfold unsignedRapidity
  rw [htR,← Real.cosh_log hr,← Real.cosh_abs (Real.log r)]
  exact Real.arcosh_cosh (abs_nonneg _)

/-- The same t relates the normalized spinors in both critical equations, with
the inverse phase giving conj t in the second. Both equations are indispensable.
The logarithm here is the actual ratio entering exp(i γj log(B/A)). -/
theorem norm_log_is_dihedral (G : Frame) {u v : Spinor}
    (hu : sizeSq u = 1) (hv : sizeSq v = 1) {t : ℂ}
    (frontMatch : transport G u = scale t v)
    (spinorStationary : act G.val v = scale (conj t) u) :
    unsignedRapidity G = |Real.log (sizeSq (transport G u) / sizeSq u)| := by
  have hn : u ≠ (0,0) := by rintro rfl; simp [sizeSq] at hu
  have hr : 0 < sizeSq (transport G u) := sizeSq_pos (transport_ne_zero G hn)
  have hs : sizeSq (transport G u) = normSq t := by rw [frontMatch,sizeSq_scale,hv,mul_one]
  have he : act (boostGram G) u = scale (normSq t : ℂ) u := by
    rw [boostGram_action,frontMatch,act_scale,spinorStationary,normSq_eq_conj_mul_self]
    apply Prod.ext <;> simp [scale] <;> ring
  rw [hu,div_one,hs]
  exact unsignedRapidity_of_eigen G hn (hs ▸ hr) he

#print axioms boostGram_action
#print axioms characteristic_at_spinor
#print axioms norm_log_is_dihedral
end
end LQG.SpinFoam
