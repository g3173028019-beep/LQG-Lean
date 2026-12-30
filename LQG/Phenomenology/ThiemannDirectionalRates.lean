import LQG.Phenomenology.ThiemannIsotropic

/-!
# Directional expansion and an exact vacuum slice of Thiemann Bianchi I
Following arXiv:2603.18175 (10)–(17): differentiate the *actual* cyclic
Hamiltonian with respect to each holonomy phase. On (x,0,0) all densities
vanish, while the directional expansion need not vanish. A phase-space
identity on this vacuum slice is not a late-time attractor theorem.
-/
namespace LQG.Phenomenology.Thiemann

open LQG.Phenomenology.FlatFLRW
noncomputable section

def pFirst (M : Model) (x y z : ℝ) : ℝ :=
  Real.cos x*Real.sin y*(1-lorentz M*(Real.cos x+Real.cos z)*(Real.cos y+Real.cos z)) +
  Real.sin x*Real.sin y*lorentz M*Real.sin x*(Real.cos y+Real.cos z)

def pLast (M : Model) (x y z : ℝ) : ℝ :=
  Real.sin x*Real.sin y*lorentz M*Real.sin z*(Real.cos x+Real.cos y+2*Real.cos z)

private theorem pair_first_deriv (M : Model) (x y z : ℝ) :
    HasDerivAt (fun t => pairTerm M t y z) (pFirst M x y z) x := by
  have hd := (((Real.hasDerivAt_cos x).add_const (Real.cos z)).const_mul (lorentz M)).mul_const
    (Real.cos y+Real.cos z)
  have h := ((Real.hasDerivAt_sin x).mul_const (Real.sin y)).mul ((hasDerivAt_const x (1:ℝ)).sub hd)
  apply h.congr_deriv
  simp only [Pi.sub_apply]
  unfold pFirst
  ring

private theorem pair_swap (M : Model) (x y z : ℝ) : pairTerm M x y z = pairTerm M y x z := by
  unfold pairTerm; ring

private theorem pair_second_deriv (M : Model) (x y z : ℝ) :
    HasDerivAt (fun t => pairTerm M x t z) (pFirst M y x z) y := by
  simp_rw [pair_swap M x _ z]
  exact pair_first_deriv M y x z

private theorem pair_last_deriv (M : Model) (x y z : ℝ) :
    HasDerivAt (fun t => pairTerm M x y t) (pLast M x y z) z := by
  have hl := ((Real.hasDerivAt_cos z).const_add (Real.cos x)).const_mul (lorentz M)
  have hr := (Real.hasDerivAt_cos z).const_add (Real.cos y)
  have h := (((hasDerivAt_const z (1:ℝ)).sub (hl.mul hr)).const_mul (Real.sin x*Real.sin y))
  apply h.congr_deriv
  unfold pLast
  ring

def grad (M : Model) (x y z : ℝ) : ℝ :=
  pFirst M x y z + pLast M y z x + pFirst M x z y

theorem F_dir (M : Model) (x y z : ℝ) :
    HasDerivAt (fun u => F M u y z) (grad M x y z) x :=
  ((pair_first_deriv M x y z).add (pair_last_deriv M y z x)).add (pair_second_deriv M z x y)

theorem F_cyclic (M : Model) (x y z : ℝ) : F M x y z = F M y z x := by unfold F; ring

theorem F_all_dir (M : Model) (x y z : ℝ) :
    deriv (fun u => F M u y z) x = grad M x y z ∧
    deriv (fun u => F M x u z) y = grad M y z x ∧
    deriv (fun u => F M x y u) z = grad M z x y := by
  refine ⟨(F_dir M x y z).deriv, ?_, ?_⟩
  · have he : (fun u => F M x u z) = fun u => F M u z x := by funext u; exact F_cyclic M x u z
    rw [he, (F_dir M y z x).deriv]
  · have he : (fun u => F M x y u) = fun u => F M u x y := by funext u; exact (F_cyclic M u x y).symm
    rw [he, (F_dir M z x y).deriv]

/-- q_i = (d/dt)log p_i = −γ/λ ∂_i F. -/
def logTriadRate (M : Model) (x y z : ℝ) : ℝ := -M.γ / M.lam * grad M x y z

/-- Check q_i directly against the canonical c_i derivative, before rewriting
in holonomy coordinates; µ_i=λ p_i/V for a positive Bianchi triad. -/
theorem canonical_triad_rate (M : Model) (c y z V p E : ℝ) (hp : 0 < p) (hV : 0 < V) :
    (-(8*Real.pi*M.G*M.γ)/p) *
      deriv (fun a => anisotropicConstraint M ((M.lam*p/V)*a) y z V E) c =
      logTriadRate M ((M.lam*p/V)*c) y z := by
  have h := (((((F_dir M ((M.lam*p/V)*c) y z).comp c ((hasDerivAt_id c).const_mul (M.lam*p/V))).const_mul V).div_const
    (8*Real.pi*M.G*M.lam^2)).add_const E)
  have he := h.deriv
  change deriv (fun a => anisotropicConstraint M ((M.lam*p/V)*a) y z V E) c = _ at he
  rw [he]
  unfold logTriadRate
  field_simp [hp.ne',hV.ne',M.G_pos.ne',M.lam_pos.ne',Real.pi_ne_zero]
  <;> ring

def hubbleDir (M : Model) (x y z : ℝ) : ℝ :=
  (logTriadRate M y z x+logTriadRate M z x y-logTriadRate M x y z)/2
def expansion (M : Model) (x y z : ℝ) : ℝ :=
  hubbleDir M x y z+hubbleDir M y z x+hubbleDir M z x y
/-- σ²=(1/3)Σ_{i<j}(H_i−H_j)² convention, as in the cited Bianchi paper. -/
def shear (M : Model) (x y z : ℝ) : ℝ :=
  ((hubbleDir M x y z-hubbleDir M y z x)^2+(hubbleDir M y z x-hubbleDir M z x y)^2+
    (hubbleDir M z x y-hubbleDir M x y z)^2)/3

def axisRate (M : Model) (x : ℝ) : ℝ :=
  -M.γ/M.lam*Real.sin x*(1-2*lorentz M*(Real.cos x+1))

theorem axis_grad (M : Model) (x : ℝ) :
    F M x 0 0 = 0 ∧ grad M x 0 0 = 0 ∧
    grad M 0 0 x = Real.sin x * (1-2*lorentz M*(Real.cos x+1)) ∧
    grad M 0 x 0 = Real.sin x * (1-2*lorentz M*(Real.cos x+1)) := by
  refine ⟨?_,?_,?_,?_⟩ <;> simp only [F,pairTerm,grad,pFirst,pLast,Real.sin_zero,Real.cos_zero] <;> ring

theorem axis_hubble (M : Model) (x : ℝ) :
    hubbleDir M x 0 0 = axisRate M x ∧ hubbleDir M 0 0 x = 0 ∧ hubbleDir M 0 x 0 = 0 := by
  obtain ⟨_,h1,h2,h3⟩ := axis_grad M x
  simp [hubbleDir,logTriadRate,h1,h2,h3,axisRate]
  <;> ring

theorem axis_expansion_shear (M : Model) (x : ℝ) :
    expansion M x 0 0=axisRate M x ∧
    shear M x 0 0=(2/3 : ℝ)*(expansion M x 0 0)^2 := by
  obtain ⟨h1,h2,h3⟩ := axis_hubble M x
  simp [shear,expansion,h1,h2,h3]
  ring

/-- A physical zero-density point for which the normalized directional shear
is nonzero when γ≠1. A counterexample to “vacuum data imply isotropy,”
not a counterexample to a late-time claim for a different class of data. -/
theorem anisotropic_vacuum_witness (M : Model) (hγ : M.γ ≠ 1) :
    anisotropicConstraint M (Real.pi/2) 0 0 1 0 = 0 ∧
    0 < shear M (Real.pi/2) 0 0 := by
  have h := axis_grad M (Real.pi/2)
  have hx : axisRate M (Real.pi/2) ≠ 0 := by
    have hsq : M.γ^2 ≠ 1 := by
      intro he; apply hγ
      nlinarith [M.γ_pos]
    unfold axisRate lorentz A
    rw [Real.sin_pi_div_two,Real.cos_pi_div_two]
    intro he
    field_simp [M.lam_pos.ne',M.γ_pos.ne'] at he
    apply hsq
    nlinarith [M.γ_pos]
  constructor
  · simp [anisotropicConstraint,h.1]
  · rw [(axis_expansion_shear M _).2, (axis_expansion_shear M _).1]
    exact mul_pos (by norm_num) (sq_pos_of_ne_zero hx)

end
end LQG.Phenomenology.Thiemann

#print axioms LQG.Phenomenology.Thiemann.canonical_triad_rate
#print axioms LQG.Phenomenology.Thiemann.anisotropic_vacuum_witness
