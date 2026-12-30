import LQG.Canonical.SamuelSlices

/-! At fixed radius, a whole family of distinct curved slices contains the
same spacetime points. The translated hyperboloid normal used in the spin
connection calculation is the actual gradient normal of its defining
Minkowski quadratic level, including for arbitrarily large curvature. -/
namespace LQG.Canonical.Samuel
open LQG.Canonical.Cartan4
noncomputable section

def centre (T R ℓ : ℝ) : V := profile (T-ℓ*timeCoord (R/ℓ)) 0 0
def hyperNormal (ℓ : ℝ) (origin p : V) : V := ℓ⁻¹ • (p-origin)
def hypLevel (origin p : V) := eta (p-origin) (p-origin)

theorem same_shifted_loop (T R ℓ t : ℝ) (hℓ : ℓ≠0) :
    profile T R t - centre T R ℓ = ℓ • normal (R/ℓ) (timeCoord (R/ℓ)) t := by
  funext i; fin_cases i <;> norm_num [centre,normal,profile] <;> field_simp <;> ring

theorem eta_smul_l (u v : V) (r : ℝ) : eta (r • u) v=r*eta u v := by simp [eta]; ring

theorem shifted_hyperboloid (T R ℓ t : ℝ) (hℓ : 0<ℓ) :
    hypLevel (centre T R ℓ) (profile T R t)= -ℓ^2 ∧
    hyperNormal ℓ (centre T R ℓ) (profile T R t) = normal (R/ℓ) (timeCoord (R/ℓ)) t := by
  constructor
  · rw [hypLevel,same_shifted_loop T R ℓ t hℓ.ne',eta_smul_l,eta_smul_r,
        (orthonormal (R/ℓ) _ t (unit_boost _)).1]; ring
  · rw [hyperNormal,same_shifted_loop T R ℓ t hℓ.ne',smul_smul,inv_mul_cancel₀ hℓ.ne',one_smul]

/-- Differentiate the *ambient* defining equation through the selected point.
The level-set condition for a tangent v is precisely η(n,v)=0. -/
theorem level_jet (p z v : V) :
    HasDerivAt (fun u : ℝ=>hypLevel z (p+u • v)) (2*eta (p-z) v) 0 := by
  have f (u : ℝ) : hypLevel z (p+u • v) =
    eta (p-z) (p-z)+(2*eta (p-z) v)*u+eta v v*u^2 := by
    rw [hypLevel,show p+u • v-z = (p-z)+u • v by abel,eta_add_l,eta_add_r,eta_add_r,eta_smul_l,
      eta_smul_r,eta_smul_l,eta_smul_r,eta_symm v (p-z)]; ring
  simp_rw [f]
  have l:= ((hasDerivAt_const (0:ℝ) (eta (p-z) (p-z))).fun_add
      ((hasDerivAt_id (0:ℝ)).const_mul (2*eta (p-z) v))).fun_add
      (((hasDerivAt_id (0:ℝ)).fun_pow 2).const_mul (eta v v))
  simpa using l

theorem tangent_criterion (T R ℓ t : ℝ) (hℓ : 0<ℓ) (v : V) :
    deriv (fun u : ℝ=>hypLevel (centre T R ℓ) (profile T R t+u • v)) 0=0 ↔
      eta (normal (R/ℓ) (timeCoord (R/ℓ)) t) v=0 := by
  rw [(level_jet _ _ _).deriv,same_shifted_loop T R ℓ t hℓ.ne',eta_smul_l]
  simp [hℓ.ne']

#print axioms tangent_criterion
end
end LQG.Canonical.Samuel
