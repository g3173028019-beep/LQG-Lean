import LQG.Phenomenology.DecemberShearCertificate

/-!
# Derivation of the December Bianchi-I Fourier table from the cyclic Hamiltonian
Seven cosine families account for 24 real cosines / 48 signed Fourier modes.
The coefficients below are derived for independent K,C before specializing
to the physical relation. The split keeps the common-phase-independent
modes distinct from all other modes, as required in the transverse argument.
-/
namespace LQG.Phenomenology.December2026

open LQG.Phenomenology.FlatFLRW LQG.Phenomenology.Thiemann
noncomputable section

def cyc (f : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ := f x y z+f y z x+f z x y
def symSix (f : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ := cyc f x y z+cyc f x z y

def zeroModes (k c x y z : ℝ) : ℝ :=
  k/8*cyc (fun a b _ => Real.cos (2*a-2*b)) x y z +
  k/8*cyc (fun a b d => Real.cos (2*a-b-d)) x y z +
  (k/4-c/2)*cyc (fun a b _ => Real.cos (a-b)) x y z

def rotatingModes (k c x y z : ℝ) : ℝ :=
  (-k/8)*cyc (fun a b _ => Real.cos (2*a+2*b)) x y z -
  3*k/8*cyc (fun a b d => Real.cos (2*a+b+d)) x y z +
  k/8*symSix (fun a b d => Real.cos (2*a+b-d)) x y z +
  (-k/4+c/2)*cyc (fun a b _ => Real.cos (a+b)) x y z

def pairPolynomial (k c x y z : ℝ) : ℝ :=
  Real.sin x*Real.sin y * (k*(Real.cos x+Real.cos z)*(Real.cos y+Real.cos z)-c)

theorem Fourier_exact (k c x y z : ℝ) :
    cyc (pairPolynomial k c) x y z = zeroModes k c x y z + rotatingModes k c x y z := by
  unfold cyc pairPolynomial zeroModes rotatingModes symSix cyc
  simp only [Real.cos_add,Real.cos_sub,Real.sin_add,Real.sin_sub,Real.sin_two_mul,Real.cos_two_mul]
  ring_nf

theorem physical_pair (M : Model) (x y z : ℝ) :
    -(C0 M.γ)*pairTerm M x y z=pairPolynomial (K M.γ) (C0 M.γ) x y z := by
  unfold pairTerm pairPolynomial lorentz A K C0
  field_simp [M.γ_pos.ne']
  <;> ring

theorem physical_W_table (M : Model) (x y z : ℝ) :
    -(C0 M.γ)*F M x y z =
      zeroModes (K M.γ) (C0 M.γ) x y z + rotatingModes (K M.γ) (C0 M.γ) x y z := by
  rw [← Fourier_exact]
  unfold F cyc
  rw [mul_add,mul_add,physical_pair,physical_pair,physical_pair]

theorem zeroModes_shift (k c B x y z : ℝ) :
    zeroModes k c (B+x) (B+y) (B+z) = zeroModes k c x y z := by
  unfold zeroModes cyc
  ring_nf

/-- Absolute second-derivative envelope for the nonzero-total-harmonic
families (the fourth coefficient is k/4−c/2 in the physical range). -/
def rotatingEnvelope (k c a b d : ℝ) : ℝ :=
  k/8*cyc (fun x y _ => (2*x+2*y)^2) a b d +
  3*k/8*cyc (fun x y z => (2*x+y+z)^2) a b d +
  k/8*symSix (fun x y z => (2*x+y-z)^2) a b d +
  (k/4-c/2)*cyc (fun x y _ => (x+y)^2) a b d

def fixedEnvelope (k c a b d : ℝ) : ℝ :=
  k/8*cyc (fun x y _ => (2*x-2*y)^2) a b d +
  k/8*cyc (fun x y z => (2*x-y-z)^2) a b d +
  (k/4-c/2)*cyc (fun x y _ => (x-y)^2) a b d

theorem tracefree_envelopes (k c a b d : ℝ) (ht : a+b+d=0) :
    rotatingEnvelope k c a b d = (23*k/8-c/2)*(a^2+b^2+d^2) ∧
    fixedEnvelope k c a b d = (27*k/8-3*c/2)*(a^2+b^2+d^2) := by
  have he : d= -a-b := by linarith
  subst d
  constructor <;> simp only [rotatingEnvelope,fixedEnvelope,symSix,cyc] <;> ring

theorem physical_envelopes (M : Model) (a b d : ℝ) (ht : a+b+d=0) :
    rotatingEnvelope (K M.γ) (C0 M.γ) a b d = Lr M.γ*(a^2+b^2+d^2) ∧
    fixedEnvelope (K M.γ) (C0 M.γ) a b d = L0 M.γ*(a^2+b^2+d^2) :=
  tracefree_envelopes _ _ _ _ _ ht

end
end LQG.Phenomenology.December2026

#print axioms LQG.Phenomenology.December2026.physical_W_table
#print axioms LQG.Phenomenology.December2026.physical_envelopes
