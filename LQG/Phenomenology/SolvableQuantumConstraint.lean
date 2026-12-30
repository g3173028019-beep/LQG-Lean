import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! # Polymer gravitational constraint in the solvable ordering
ACS arXiv:0710.3565v4, §III, (25)–(33). The open holonomy chart is
0<b<π/λ, κ=√(12πG). The differential expression (κ sin(λb)/λ ∂b)²
is conjugated to the free spatial second derivative; it is not the
effective Friedmann equation or the claim that an unbounded volume
is finite for a generic positive-frequency state.
-/
namespace LQG.Phenomenology.SolvableConstraint
open Real Set Filter Topology
noncomputable section

def X (ell κ b : ℝ) := log (tan (ell*b/2))/κ
def B (ell κ x : ℝ) := 2*arctan (exp (κ*x))/ell

def chart (ell : ℝ) := Ioo (0:ℝ) (π/ell)

theorem angles {ell b : ℝ} (hl : 0<ell) (hb : b∈chart ell) :
    0<ell*b/2 ∧ ell*b/2<π/2 := by
  obtain ⟨h0,hb⟩:=hb
  have hh:= (lt_div_iff₀ hl).mp hb
  constructor
  · positivity
  · linarith [mul_comm ell b]

theorem X_B {ell κ : ℝ} (hl : 0<ell) (hk : 0<κ) (x : ℝ) :
    X ell κ (B ell κ x)=x := by
  unfold B X
  rw [show ell*(2*arctan (exp (κ*x))/ell)/2 = arctan (exp (κ*x)) by field_simp,
      tan_arctan,log_exp]
  field_simp

theorem B_X {ell κ b : ℝ} (hl : 0<ell) (hk : 0<κ) (hb : b∈chart ell) :
    B ell κ (X ell κ b)=b := by
  obtain ⟨hpos,hup⟩:=angles hl hb
  have ht:=tan_pos_of_pos_of_lt_pi_div_two hpos hup
  unfold X B
  rw [show κ*(log (tan (ell*b/2))/κ) = log (tan (ell*b/2)) by field_simp,
    exp_log ht,arctan_tan (by linarith [pi_pos]) hup]
  field_simp

theorem B_mem {ell : ℝ} (hl : 0<ell) (κ x : ℝ) : B ell κ x∈chart ell := by
  change 0<2*arctan (exp (κ*x))/ell ∧ 2*arctan (exp (κ*x))/ell<π/ell
  constructor
  · positivity
  · apply (div_lt_div_iff_of_pos_right hl).2
    linarith [arctan_lt_pi_div_two (exp (κ*x))]

theorem X_deriv {ell κ b : ℝ} (hl : 0<ell) (hk : 0<κ) (hb : b∈chart ell) :
    HasDerivAt (X ell κ) (ell/(κ*sin (ell*b))) b := by
  obtain ⟨hpos,hup⟩:=angles hl hb
  let α:=ell*b/2
  have hc : 0<cos α := cos_pos_of_mem_Ioo ⟨by dsimp [α]; linarith [pi_pos],hup⟩
  have hs : 0<sin α := sin_pos_of_pos_of_lt_pi hpos (by dsimp [α]; linarith [pi_pos])
  have ht : 0<tan α := tan_pos_of_pos_of_lt_pi_div_two hpos hup
  have hinner : HasDerivAt (fun s : ℝ=>ell*s/2) (ell/2) b := by
    simpa using ((hasDerivAt_id b).const_mul ell).div_const 2
  have hhTan : HasDerivAt (fun s:ℝ=>Real.tan (ell*s/2)) (1/cos α^2*(ell/2)) b :=
    by
      dsimp [α] at hc ⊢
      exact (Real.hasDerivAt_tan (x:=ell*b/2) hc.ne').comp b hinner
  have hh := (hhTan.log (show Real.tan (ell*b/2) ≠ 0 from ht.ne')).div_const κ
  apply hh.congr_deriv
  change 1/cos α^2*(ell/2)/tan α/κ = _
  rw [show ell*b=2*α by dsimp [α];ring,sin_two_mul,tan_eq_sin_div_cos]
  field_simp [hc.ne',hs.ne',hk.ne']

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Gravitational first-order expression before squaring. -/
def polymerD (ell κ : ℝ) (f : ℝ→E) (b : ℝ) := (κ*sin (ell*b)/ell) • deriv f b

theorem D_pullback {ell κ b : ℝ} (hl : 0<ell) (hk : 0<κ) (hb : b∈chart ell)
    {f : ℝ→E} (hf : DifferentiableAt ℝ f (X ell κ b)) :
    polymerD ell κ (f ∘ X ell κ) b = deriv f (X ell κ b) := by
  obtain ⟨hlo,hhi⟩:=angles hl hb
  have hs:=sin_pos_of_pos_of_lt_pi (show 0<ell*b by linarith) (show ell*b<π by linarith)
  unfold polymerD
  rw [(hf.hasDerivAt.scomp b (X_deriv hl hk hb)).deriv,smul_smul,
    show (κ*sin (ell*b)/ell)*(ell/(κ*sin (ell*b)))=1 by field_simp,one_smul]

/-- Conjugation of the genuine second-order gravitational operator on any
twice differentiable test wave; no Hilbert-space self-adjoint closure is
inferred from an identity on this chart. -/
theorem D2_pullback {ell κ b : ℝ} (hl : 0<ell) (hk : 0<κ) (hb : b∈chart ell)
    {f : ℝ→E} (hf : Differentiable ℝ f) (hdf : DifferentiableAt ℝ (deriv f) (X ell κ b)) :
    polymerD ell κ (polymerD ell κ (f ∘ X ell κ)) b =
      deriv (deriv f) (X ell κ b) := by
  have he : polymerD ell κ (f∘X ell κ) =ᶠ[𝓝 b] (deriv f)∘X ell κ := by
    filter_upwards [Ioo_mem_nhds hb.1 hb.2] with y hy
    exact D_pullback hl hk hy (hf _)
  calc
    _ = polymerD ell κ ((deriv f)∘X ell κ) b := by
      exact congrArg ((κ * sin (ell*b)/ell) • ·) he.deriv_eq
    _ = _ := D_pullback hl hk hb hdf

end
end LQG.Phenomenology.SolvableConstraint

#print axioms LQG.Phenomenology.SolvableConstraint.B_X
#print axioms LQG.Phenomenology.SolvableConstraint.D2_pullback
