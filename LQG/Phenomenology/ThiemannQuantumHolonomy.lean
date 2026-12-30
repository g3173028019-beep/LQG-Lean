import LQG.Phenomenology.ThiemannIsotropic
import LQG.Phenomenology.ThiemannQuantumInterface

/-! # Physical holonomy coordinate and the mixed-signature quantum constraint
In arXiv:1906.05315v1 (32)–(36), y=cot b eliminates both holonomy
frequencies. The reduced operator (scaled by 12πG) is
(γ²−y²)∂²_y−y∂_y. We start with the actual ordered squares of vector
fields, not a postulated principal symbol. Its finite zero is precisely
the independent effective de Sitter vacuum, not the zero-curvature root. -/
namespace LQG.Phenomenology.ThiemannQuantum
open LQG.Phenomenology.FlatFLRW LQG.Phenomenology.Thiemann Filter
open scoped Topology
noncomputable section

def weightedD (n:ℝ)(f:ℝ→ℝ)(b:ℝ):ℝ:=Real.sin (n*b)*deriv f b
def holonomyOp (M:Model)(f:ℝ→ℝ)(b:ℝ):ℝ:=M.γ^2*(weightedD 1 (weightedD 1 f) b -
    lorentz M*weightedD 2 (weightedD 2 f) b)
def principal(M:Model)(b:ℝ):ℝ:=M.γ^2*(Real.sin b^2-lorentz M*Real.sin (2*b)^2)
def drift(M:Model)(b:ℝ):ℝ:=M.γ^2*(Real.sin b*Real.cos b-2*lorentz M*Real.sin (2*b)*Real.cos (2*b))
def cotSlope (b:ℝ):ℝ:= -1/(Real.sin b)^2
def cotAccel (b:ℝ):ℝ:=2*Real.cos b/(Real.sin b)^3

theorem sq_field (n b:ℝ)(f:ℝ→ℝ)(hf:DifferentiableAt ℝ (deriv f) b):
    weightedD n (weightedD n f) b=Real.sin (n*b)^2*deriv (deriv f) b+
      n*Real.sin (n*b)*Real.cos (n*b)*deriv f b:=by
  have h:HasDerivAt (fun z:ℝ=>n*z) n b:=by simpa using (hasDerivAt_id b).const_mul n
  have D:HasDerivAt (weightedD n f) _ b:=h.sin.mul hf.hasDerivAt
  change Real.sin (n*b)*deriv (weightedD n f) b=_
  rw [D.deriv];ring

theorem op_expands (M:Model)(f:ℝ→ℝ)(b:ℝ)(hf:DifferentiableAt ℝ (deriv f) b):
    holonomyOp M f b=principal M b*deriv (deriv f) b+drift M b*deriv f b:=by
  rw [holonomyOp,sq_field 1 b f hf,sq_field 2 b f hf]
  simp only [one_mul,principal,drift];ring

theorem d_cot {b:ℝ}(hb:Real.sin b≠0):HasDerivAt Real.cot (cotSlope b) b:=by
  have d:= (Real.hasDerivAt_cos b).div (Real.hasDerivAt_sin b) hb
  rw [show Real.cot=(fun z=>Real.cos z/Real.sin z) from funext Real.cot_eq_cos_div_sin]
  apply d.congr_deriv
  unfold cotSlope;field_simp [hb];nlinarith [Real.sin_sq_add_cos_sq b]

theorem dd_cot {b:ℝ}(hb:Real.sin b≠0):HasDerivAt cotSlope (cotAccel b) b:=by
  have h:= (hasDerivAt_const b (-1:ℝ)).div ((Real.hasDerivAt_sin b).pow 2) (pow_ne_zero 2 hb)
  apply h.congr_deriv;unfold cotAccel;simp only [Pi.pow_apply];field_simp [hb];ring

theorem y_symbol (M:Model){b:ℝ}(hb:Real.sin b≠0):
    principal M b*cotSlope b^2=M.γ^2-Real.cot b^2 ∧
    principal M b*cotAccel b+drift M b*cotSlope b= -Real.cot b:=by
  have h:=Real.sin_sq_add_cos_sq b
  constructor
  · unfold principal cotSlope lorentz A;rw [Real.sin_two_mul,Real.cot_eq_cos_div_sin]
    field_simp [M.γ_pos.ne',hb]
    linear_combination -4*(M.γ^2)*h
  · unfold principal cotAccel drift cotSlope lorentz A
    rw [Real.sin_two_mul,Real.cos_two_mul,Real.cot_eq_cos_div_sin];field_simp [M.γ_pos.ne',hb]
    ring

theorem quantum_effective_symbol (M:Model)(b:ℝ):principal M b= -densityX M (Real.sin b^2)/rhoC M:=by
  unfold principal lorentz densityX A;rw [Real.sin_two_mul]
  field_simp [M.γ_pos.ne',(rhoC_pos M).ne']
  linear_combination -4*(1+M.γ^2)*Real.sin b^2*(Real.sin_sq_add_cos_sq b)

theorem finite_zero_is_deSitter (M:Model){b:ℝ}(hb:Real.sin b≠0)(h:principal M b=0):
    Real.sin b^2=1/A M ∧ hubbleSqX M (Real.sin b^2)=1/(M.lam^2*(A M)^2):=by
  rw [quantum_effective_symbol,div_eq_zero_iff] at h
  have z:densityX M (Real.sin b^2)=0:=neg_eq_zero.mp (h.resolve_right (rhoC_pos M).ne')
  have a:=((zero_density_sectors M).1 _).mp z
  have x:=a.resolve_left (pow_ne_zero 2 hb)
  exact ⟨x,x ▸ (zero_density_sectors M).2.2⟩

end
end LQG.Phenomenology.ThiemannQuantum
#print axioms LQG.Phenomenology.ThiemannQuantum.y_symbol
#print axioms LQG.Phenomenology.ThiemannQuantum.finite_zero_is_deSitter
