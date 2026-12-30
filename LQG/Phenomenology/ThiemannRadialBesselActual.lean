import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.Tactic

/-! # The actual Mathlib Bessel functions solve the transformed TR constraint
This is a small targeted bridge to the known first-order recurrences for
Complex.besselJ. All derivatives are honest complex derivatives on the
slit plane and in particular on the positive radial ray. No spectral
normalization or completeness is an assumption of the differential equation.
-/
namespace LQG.Phenomenology.TRBessel
open Complex Filter
open scoped Topology
noncomputable section

def radialH (q : ℂ → ℂ) (s : ℂ) : ℂ :=
  -(s^2 * deriv (deriv q) s + s * deriv q s + s^2*q s)

theorem bessel_radial (a : ℂ) {s : ℂ} (hs : s ∈ slitPlane) :
    radialH (besselJ a) s = -a^2 * besselJ a s := by
  let J := besselJ a
  let K := besselJ (a+1)
  have E : (fun z : ℂ => z * deriv J z) =ᶠ[𝓝 s]
             (fun z : ℂ => a*J z-z*K z) :=
    (isOpen_slitPlane.mem_nhds hs).mono (fun z hz =>
      mul_deriv_besselJ_eq_besselJ_add_one a hz)
  have j : DifferentiableAt ℂ J s := (analyticAt_besselJ a hs).differentiableAt
  have k : DifferentiableAt ℂ K s := (analyticAt_besselJ (a+1) hs).differentiableAt
  have dj : DifferentiableAt ℂ (deriv J) s :=
    (analyticAt_besselJ a hs).deriv.differentiableAt
  have left := (hasDerivAt_id s).mul dj.hasDerivAt
  have right := (j.hasDerivAt.const_mul a).sub ((hasDerivAt_id s).mul k.hasDerivAt)
  have derivative := left.unique (right.congr_of_eventuallyEq E)
  have r1 : s*deriv J s=a*J s-s*K s:=E.self_of_nhds
  have r2 : s*deriv K s=s*J s-(a+1)*K s:=by
    simpa [K,J] using mul_deriv_besselJ_eq_besselJ_sub_one (a+1) hs
  change -(s^2*deriv (deriv J) s+s*deriv J s+s^2*J s)= -a^2*J s
  dsimp only [id_eq] at derivative
  linear_combination -s*derivative + s*r2 - a*r1

theorem positive_branch (k : ℝ) {s : ℂ} (h : s ∈ slitPlane) :
    radialH (besselJ ((k : ℂ)*I)) s = (k : ℂ)^2 * besselJ ((k : ℂ)*I) s := by
  rw [bessel_radial _ h,mul_pow,I_sq];ring

theorem negative_branch (κ : ℝ) {s : ℂ} (h : s ∈ slitPlane) :
    radialH (besselJ (κ : ℂ)) s = -(κ : ℂ)^2*besselJ (κ : ℂ) s :=
  bessel_radial _ h

end
end LQG.Phenomenology.TRBessel
#print axioms LQG.Phenomenology.TRBessel.bessel_radial
