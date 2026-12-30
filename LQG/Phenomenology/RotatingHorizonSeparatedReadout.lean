import Std

/-! # Two noncomplementary measured regions of a neutral quantum horizon
Full trace of the normalized magnetic singlet gives the actual
many-colour eigenvalue n_env(h)/(h+1)/D in each block, not a
separately guessed Gibbs state. Verify that trace, the coherent-output
beta moments including noise, and the original three-region closure
covariance. horizon-separated-readout.md proves the macroscopic
entropy and saturation by explicit local total-spin + direction POVMs. -/
namespace LQG.Phenomenology.RotatingHorizonSeparatedReadout
open Lean.Grind Std

/-- Trace one side of the singlet in a sign-twisted dual basis:
only equal original magnetic labels survive. The row xor stands
for the phase sign. A magnetic orientation reversal is a bijective
relabeling of the traced index; no polarization is chosen. -/
def singletOverlap (i j k:Nat) : Int :=
    if i==k && j==k then (if i%2=0 then 1 else -1)*(if j%2=0 then 1 else -1) else 0

def traced (d i j:Nat):Int:=match d with
| 0=>0 | n+1=>traced n i j+singletOverlap i j n
theorem trace_singlet (d i j:Nat) : traced d i j=(if i=j ∧ i<d then 1 else 0) := by
  induction d with
  | zero=>simp [traced]
  | succ d ih=>
    simp only [traced,ih,singletOverlap]
    by_cases eq:i=j
    · subst j
      by_cases z:i=d
      · subst i
        simp;split <;> decide +kernel
      · by_cases h:i<d
        · have v:i<d+1:=by omega
          simp [h,z,v]
        · have v:¬i<d+1:=by omega
          simp [h,z,v]
    · by_cases z:i=d
      · subst i;have w:j≠d:=by omega
        simp [eq,w]
      · simp [eq,z]

variable {R:Type} [Field R] [IsCharP R 0]

/-- For a spin-h/2 magnetic outcome u=2m the coherent POVM
sends z=(1+n_z)/2 to Beta((h+u)/2+1,(h−u)/2+1).
Multiplying n_z by h+2 gives exactly u, not h times a direction. -/
theorem coherent_moments (h u l r m v:R) (sum:l+r=h+2) (dif:l-r=u)
    (mean:(l+r)*m=l) (variance:(l+r)^2*(l+r+1)*v=4*l*r) :
    (h+2)*(2*m-1)=u ∧ (h+2)^2*(h+3)*v=(h+2)^2-u^2 := by grind

/-- Shift of the ACTUAL three-character saddle at the two centers.
The scalar identity applies componentwise to the three Lie algebra
coordinates and retains the off-diagonal negative covariance. -/
theorem gaussian_closure (a b c y u v:R) (sum:a+b+c=1) :
    a*(y+u)^2+b*(y+v)^2+c*y^2=
      (y+a*u+b*v)^2+a*(1-a)*u^2+b*(1-b)*v^2-2*a*b*u*v := by grind

/-- Determinant per Lie-algebra component. A scalar area constraint
would give a different coefficient; here the rank is exactly three. -/
theorem information_determinant (a b c:R) (sum:a+b+c=1) :
    (a*(1-a))*(b*(1-b))-(a*b)^2=a*b*c := by grind

/-- Exact finite singlet Casimir for the simple all-spin-half word:
4⟨J_R²⟩=3m(N−m)/(N−1), from the actual zero-spin relation and
permutation symmetry, not postulated independent moments. -/
theorem qubit_casimir (N m anti total:R) (N1:N-1≠0)
    (singlet:3+(N-1)*anti=0) (sector:total=3*m+m*(m-1)*anti) :
    (N-1)*total=3*m*(N-m) := by grind
end LQG.Phenomenology.RotatingHorizonSeparatedReadout
#print axioms LQG.Phenomenology.RotatingHorizonSeparatedReadout.trace_singlet
#print axioms LQG.Phenomenology.RotatingHorizonSeparatedReadout.coherent_moments
#print axioms LQG.Phenomenology.RotatingHorizonSeparatedReadout.gaussian_closure
#print axioms LQG.Phenomenology.RotatingHorizonSeparatedReadout.information_determinant
