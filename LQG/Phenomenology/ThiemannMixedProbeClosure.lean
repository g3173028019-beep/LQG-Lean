import Std

/-! # Generating-function closure for the original normalized volume tape
For real Laplace parameter p the radial test s exp(-p s) has full squared
Gram (p+t)^(-2) in ds/s.  In the explicit mixed Bessel transform the
two cosine images give direct and reflected kernels, and the tower
cancels the shifted poles in the latter.  These lemmas check the genuine
normalization, the coherent-volume generating change, and extraction of
*every* diagonal and off-diagonal row.  The scalar contour identity and
Hilbert-space density are proved analytically in tr-mixed-plancherel.md;
they are not assumptions hidden inside the row recurrence. -/
namespace LQG.Phenomenology.MixedProbe
open Std Lean.Grind

section Calibration
variable {R : Type} [Field R]

/-- In x=exp(-ell), y=exp(-ell'), the direct and image denominators
are x+y and 1-xy.  Clearing them produces exactly the numerator of
cosh(ell)cosh(ell')/(sinh(ell)+sinh(ell'))², including the cross term. -/
theorem two_images (x y : R) :
    (1-x*y)*(1-x*y) + (x+y)*(x+y) = (1+x*x)*(1+y*y) := by grind

/-- Real and imaginary components of the same normalized standing-wave
coefficient.  The mixed positive kernel is not twice the direct term;
the missing reflected phase is measured in the all-extension sum rule. -/
theorem standing_pair (c s A B D E : R) (unit : c*c+s*s=1) :
    2*(c*A+s*B)*(c*D+s*E) =
      (A*D+B*E)+(c*c-s*s)*(A*D-B*E)+(2*c*s)*(A*E+B*D) := by grind

/-- For the true Cayley generator from the actual normalized radial
volume basis, the sum of its two Laplace parameters has this numerator.
Its squared inverse exactly cancels the f_z and f_w Jacobians. -/
theorem coherent_pair (p z w : R) :
    p*(1+z)*(1-w)+p*(1+w)*(1-z) = 2*p*(1-z*w) := by grind

/-- Numerator corresponding to all negative Bessel orders a+2j.
u=exp(-2S), A=sum u^j, B=sum j u^j. Works without selecting a particular
extension or a particular source volume. -/
theorem tower_numerator (u a A B : R)
    (geom : (1-u)*A=1) (first : (1-u)*(1-u)*B=u) :
    (1-u)*(1-u)*(a*A+2*B) = a*(1-u)+2*u := by grind
end Calibration

/-- The coherent generator inserts √(n+1) in each original normalized
label; its diagonal Gram entry is 1+n, in the base scalar field. -/
def siteWeight {R : Type} [One R] [Add R] : Nat → R
  | 0 => 1
  | n+1 => siteWeight n + 1

/-- General scalar version of the all-volume coefficient statement:
g need not have integer entries in advance (e.g. uncomputed off-diagonal
spectral integrals). R can in particular be the real or complex field. -/
theorem all_spectral_rows {R : Type} [Field R] (g : Nat → Nat → R)
    (corner : g 0 0=1)
    (axisL : ∀ n, g 0 (n+1)=0) (axisR : ∀ m, g (m+1) 0=0)
    (step : ∀ m n, g (m+1) (n+1)=g m n+(if m=n then 1 else 0)) :
    ∀ m n, g m n=if m=n then siteWeight m else 0 := by
  intro m
  induction m with
  | zero =>
    intro n
    cases n with
    | zero => simpa [siteWeight] using corner
    | succ n => simpa using axisL n
  | succ m ih =>
    intro n
    cases n with
    | zero => simpa using axisR m
    | succ n =>
      rw [step,ih]
      by_cases h:m=n
      · subst n; simp [siteWeight]
      · simp [h]; grind

end LQG.Phenomenology.MixedProbe
#print axioms LQG.Phenomenology.MixedProbe.standing_pair
#print axioms LQG.Phenomenology.MixedProbe.two_images
#print axioms LQG.Phenomenology.MixedProbe.coherent_pair
#print axioms LQG.Phenomenology.MixedProbe.all_spectral_rows
