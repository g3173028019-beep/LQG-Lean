import Std

/-! # Original mLQC-I bounce: the first nonvanishing *two* quantum scales
At the densitized Thiemann turn, the first derivative of the true matter
symbol vanishes.  The Hubble symbol has a nonzero *linear* envelope
term, whereas the density at order 1/K sees the *second* envelope jet.
Here we run the actual 0,±1,±2 stencil on those jets and relate their
coefficients to the physical clock/volume detector. The continuum packet
and convergence of bounded spectral tests are in tr-bounce-fluctuations.md. -/
namespace LQG.Phenomenology.TRBounceFluctuation
open Lean.Grind Std
variable {R:Type} [Field R]

/-- Common-carrier envelope jets at the original shifts, twice the
usual Taylor values to keep all shifts integral in the polynomial. -/
def jet (u v w e r:R) : R := 2*u+2*r*e*v+r^2*e^2*w

/-- Real/imaginary components after applying D. Here 4d_±1=4g,
4d_±2=−(1+g), and 4d₀=2(1−3g). The factor four is retained. -/
def densityJet (g c s u v w e:R) : R×R :=
  let a:=1+g; let c₂:=2*c^2-1; let s₂:=2*s*c
  let p:=jet u v w e 1; let q:=jet u v w e (-1)
  let b:=jet u v w e 2; let h:=jet u v w e (-2)
  (2*(1-3*g)*jet u v w e 0 +4*g*c*(p+q)-a*c₂*(b+h),
    4*g*s*(p-q)-a*s₂*(b-h))

/-- Original i[N,D] band factor −ir; once again 4 times the stencil.
Both signs of the chronological turn are covered by the unrestricted s. -/
def hubbleJet (g c s u v w e:R) : R×R :=
  let a:=1+g; let c₂:=2*c^2-1; let s₂:=2*s*c
  let p:=jet u v w e 1; let q:=jet u v w e (-1)
  let b:=jet u v w e 2; let h:=jet u v w e (-2)
  (4*g*s*(p+q)-2*a*s₂*(b+h), -4*g*c*(p-q)+2*a*c₂*(b-h))

/-- Evaluate at the true turn c=g/(1+g): no linear density fluctuation,
no constant Hubble, nonzero conjugate Hubble and second density jets. -/
theorem true_bounce_jets (g c s Q u v w e:R)
    (phase:(1+g)*c=g) (circle:c^2+s^2=1) (bound:(1+g)*Q=1) :
    densityJet g c s u v w e =
      (8*Q*u+8*(1+g)*s^2*e^2*w, 0) ∧
    hubbleJet g c s u v w e =
      (-24*g*s*e^2*w,-16*(1+g)*s^2*e*v) := by
  simp only [densityJet,hubbleJet,jet]
  constructor <;> apply Prod.ext <;> dsimp <;> grind

/-- In physical units let p=b'(t_B), where Q=4p². Window width in
actual N is √K/(2p), while h scales with 1/(4γ√Δ). 4KΔρ/ρc and
K H_r² coincide to leading fluctuation order only after the factor
4γ²Δ(1+γ²)/(1+2γ²); it is neither one nor the classical GR constant. -/
theorem normalized_pair (g p gamma ell c s C S:R)
    (coupling:g=gamma^2) (atTurn:(1+g)*c=g) (circ:c^2+s^2=1)
    (jac:4*(1+g)*p^2=1) (hscale:gamma*ell*C=p*(1+g)*s^2)
    (dscale:S=4*p^2*(1+g)*s^2) :
    S=s^2 ∧ (1+g)^2*S=1+2*g ∧
    4*g*ell^2*(1+g)*C^2=(1+2*g)*S := by
  have aux : (1+g)^2*s^2=1+2*g := by grind
  have HS : S=s^2 := by grind
  constructor
  · exact HS
  · refine ⟨by grind, ?_⟩
    have scale:=congrArg (fun t:R => t^2) hscale
    grind

end LQG.Phenomenology.TRBounceFluctuation
#print axioms LQG.Phenomenology.TRBounceFluctuation.true_bounce_jets
#print axioms LQG.Phenomenology.TRBounceFluctuation.normalized_pair
