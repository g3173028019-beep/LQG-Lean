import LQG.Phenomenology.DecemberUniformRadial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Nonperturbative barrier in the December effective Bianchi phase portrait
Integrate the directional derivative bound for the actual Hamiltonian. Then
the massless constraint and the conserved amplitude exclude B=−π/2 for the
specified open interval of remote-classical fractions. The actual expanding
vacuum root is evaluated with sign. This is independent of sampling initial
conditions and does not select all high-shear outcomes.
-/
namespace LQG.Phenomenology.December2026

open LQG.Phenomenology.FlatFLRW LQG.Phenomenology.Thiemann
noncomputable section

def W (M : Model) (x y z : ℝ) : ℝ := -(C0 M.γ)*F M x y z
def Wline (M : Model) (B a b d t : ℝ) : ℝ := W M (B+t*a) (B+t*b) (B+t*d)

theorem line_differentiable (M : Model) (B a b d : ℝ) : Differentiable ℝ (Wline M B a b d) := by
  unfold Wline W F pairTerm; fun_prop

theorem radial_scale (M : Model) (B a b d t : ℝ) :
    deriv (Wline M B (t*a) (t*b) (t*d)) 1 = deriv (Wline M B a b d) t * t := by
  have hf := (line_differentiable M B a b d t).hasDerivAt
  have hi : HasDerivAt (fun s : ℝ => s*t) t 1 := by simpa using (hasDerivAt_id (1:ℝ)).mul_const t
  have hc := (show HasDerivAt (Wline M B a b d) (deriv (Wline M B a b d) t) (1*t) by simpa only [one_mul] using hf).comp 1 hi
  have he : Wline M B (t*a) (t*b) (t*d) = (Wline M B a b d) ∘ (fun s => s*t) := by
    funext s; simp only [Wline,Function.comp_apply,mul_assoc]
  rw [he,hc.deriv]

/-- The Hessian-like upper estimate is truly integrated along the radial
segment at fixed B, not postulated as a second bound. -/
theorem integrated_hamiltonian_bound (M : Model) (hγ : M.γ=19/80) (B a b d : ℝ)
    (ht : a+b+d=0) :
    W M (B+a) (B+b) (B+d)-W M B B B ≤ Lr M.γ/2*(a^2+b^2+d^2) := by
  let N := a^2+b^2+d^2
  let g := fun t => Wline M B a b d t - (Lr M.γ*N/2)*t^2
  have hd (x : ℝ) : HasDerivAt g (deriv (Wline M B a b d) x-Lr M.γ*N*x) x := by
    apply (((line_differentiable M B a b d x).hasDerivAt).sub (((hasDerivAt_id x).pow 2).const_mul (Lr M.γ*N/2))).congr_deriv
    simp;ring
  have hdiff : Differentiable ℝ g := fun x => (hd x).differentiableAt
  obtain ⟨u,hu,he⟩ := exists_deriv_eq_slope g (by norm_num : (0:ℝ)<1)
    hdiff.continuous.continuousOn hdiff.differentiableOn
  have hr := hamiltonian_uniform_radial M hγ B (u*a) (u*b) (u*d) (by nlinarith [congrArg (fun v : ℝ => u*v) ht])
  change deriv (Wline M B (u*a) (u*b) (u*d)) 1 ≤ _ at hr
  rw [radial_scale] at hr
  have hside : deriv (Wline M B a b d) u ≤ Lr M.γ*N*u := by
    apply (le_of_mul_le_mul_right _ hu.1)
    calc
      _ ≤ _ := hr
      _ = _ := by dsimp [N];ring
  rw [(hd u).deriv] at he
  simp [g,Wline,N] at he
  dsimp [N] at hside
  linarith

theorem left_vacuum_value (M : Model) :
    W M (-Real.pi/2) (-Real.pi/2) (-Real.pi/2) = -4*M.γ^2*(1+M.γ^2) := by
  rw [show -Real.pi/2= -(Real.pi/2) by ring]
  simp [W,F,pairTerm,C0]
  <;> ring

theorem cannot_meet_left_edge (M : Model) (hγ : M.γ=19/80) {B a b d amp ρr : ℝ}
    (ht : a+b+d=0) (ha : classicalShearFraction M.γ amp < threshold M.γ)
    (hρ : 0≤ρr) (hn : a^2+b^2+d^2=amp^2*ρr)
    (hshell : ρr=W M (B+a) (B+b) (B+d)) : B ≠ -Real.pi/2 := by
  rintro rfl
  have h := integrated_hamiltonian_bound M hγ (-Real.pi/2) a b d ht
  rw [← hshell,left_vacuum_value,hn] at h
  apply forbidden_left_boundary M.γ_pos hρ ha;linarith

/-- Closed form on the diagonal, including the physical prefactor relation. -/
theorem W_isotropic (M : Model) (B : ℝ) :
    W M B B B=4*A M*Real.sin B^2*(1-A M*Real.sin B^2) := by
  unfold W F pairTerm C0 lorentz A
  have hc : Real.cos B^2 = 1-Real.sin B^2 := by linarith [Real.sin_sq_add_cos_sq B]
  field_simp [M.γ_pos.ne']
  ring_nf
  rw [hc]
  ring

def plusPhase (M : Model) : ℝ := -Real.arctan (1/M.γ)

theorem plus_root_data (M : Model) :
    -Real.pi/2 < plusPhase M ∧ plusPhase M < 0 ∧
    Real.sin (plusPhase M)^2 = 1/A M := by
  have ha := Real.arctan_lt_pi_div_two (1/M.γ)
  have hb := Real.arctan_pos.mpr (one_div_pos.mpr M.γ_pos)
  have hs : 0 ≤ 1+(1/M.γ)^2 := by positivity
  refine ⟨by unfold plusPhase;linarith,by unfold plusPhase;linarith, ?_⟩
  rw [plusPhase,Real.sin_neg,neg_sq,Real.sin_arctan,div_pow,Real.sq_sqrt hs]
  unfold A
  field_simp [M.γ_pos.ne',show 1+M.γ^2 ≠ 0 by positivity]
  <;> ring

theorem unique_open_strip_vacuum (M : Model) {B : ℝ} (hl : -Real.pi/2 < B) (hr : B < 0)
    (hzero : W M B B B=0) : B=plusPhase M := by
  have ⟨hpl,hpr,hsq⟩ := plus_root_data M
  have hs : Real.sin B < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hr (by linarith [Real.pi_pos])
  have hsp : Real.sin (plusPhase M) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt hpr (by linarith [Real.pi_pos])
  rw [W_isotropic] at hzero
  have h1 := (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) (A_pos M).ne') (pow_ne_zero _ hs.ne))
  have hq : Real.sin B^2=1/A M := by
    apply (eq_div_iff (A_pos M).ne').2; linarith
  apply Real.strictMonoOn_sin.injOn ⟨by linarith,by linarith [Real.pi_pos]⟩
    ⟨by linarith,by linarith [Real.pi_pos]⟩
  nlinarith [hsq,hq]

theorem signed_deSitter_hubble (M : Model) :
    hubblePhase M (plusPhase M)=1/(M.lam*A M) := by
  have ⟨hpl,hpr,hsq⟩ := plus_root_data M
  have hs := Real.sin_neg_of_neg_of_neg_pi_lt hpr (by linarith [Real.pi_pos])
  have hc := Real.cos_pos_of_mem_Ioo (show plusPhase M ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith,by linarith [Real.pi_pos]⟩)
  have hfactor : 1-2*A M*Real.sin (plusPhase M)^2= -1 := by rw [hsq];field_simp [(A_pos M).ne'];ring
  have hp : 0<hubblePhase M (plusPhase M) := by
    unfold hubblePhase
    rw [hfactor]
    exact div_pos (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hs hc) (by norm_num)) (mul_pos M.γ_pos M.lam_pos)
  have h := hubble_square M (plusPhase M)
  rw [hsq,(zero_density_sectors M).2.2] at h
  have h2 : (1/(M.lam*A M))^2=1/(M.lam^2*(A M)^2) := by ring
  have h3 : 0 < 1/(M.lam*A M) := one_div_pos.mpr (mul_pos M.lam_pos (A_pos M))
  nlinarith

end
end LQG.Phenomenology.December2026

#print axioms LQG.Phenomenology.December2026.cannot_meet_left_edge
#print axioms LQG.Phenomenology.December2026.signed_deSitter_hubble
