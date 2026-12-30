import Std

/-! Actual two-site cosmological preparation, at its unique finite-moment
clock. At γ=1, β=π/2, the full negative projector sums over κ=2,4,....
This checks its two-sheet change of variables, rationalization of the
Laguerre row kernel and the exact binomial coefficient cancellations for
both volume-label parities. No appeal to a finite spectral cutoff. The
absolute continuum calibration and Stirling asymptotic are derived in
notes/phenomenology/tr-two-site-power-tails.md, not hypotheses suppressed
in this algebraic checker. -/
namespace LQG.Phenomenology.TRTwoSitePowers
open Std Lean.Grind
variable {R : Type} [Field R]

/-- x=exp(-2 asinh(1))=3-2√2. With u=U/V, one has
4u/(1-u)²=(w²-1)/(w+√2)², (1+u)/(1-u)=(√2 w+1)/(w+√2).
Equalities are polynomial, so no extraneous branches are introduced. -/
theorem vertical_mobius (r w:R) (square:r*r=2) :
    let x:=3-2*r
    let U:=x*(w-1)
    let V:=w+1
    (1-x)*(1-x)=4*x ∧ V-U=(1-x)*(w+r) ∧ V+U=(1-x)*(r*w+1) ∧
      4*U*V=(1-x)*(1-x)*(w*w-1) ∧ (w+r)-r*(r*w+1)= -w ∧ r*(r*w+1)=2*w+r :=by
  dsimp only;refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> grind

/-- Rationalize (1+z+√(1+z²))^-3. Q−R·t is its numerator after
multiplying by (2z)^3. These coefficients produce the full physical rows
on every n≥3, not just their first two large-n terms. -/
theorem radical_cube (z t:R)(square:t*t=1+z*z):
    let Q:=4+6*z+6*z*z+4*z*z*z
    let A:=4+6*z+4*z*z
    (1+z+t)*(1+z-t)=2*z ∧
    (1+z-t)*(1+z-t)*(1+z-t)=Q-A*t ∧
    (1+z)*Q-2*A*(1+z*z)= -(4+2*z+4*z*z+2*z*z*z+4*z*z*z*z) :=by
  dsimp only;refine ⟨?_,?_,?_⟩ <;> grind

/-- If h_m=[z^(2m)]√(1+z²), H_m=[z^(2m)]/√(1+z²),
then h_m=−H_m/(2m−1). The signed binomial recurrence supplies H1,H2.
The four reductions distinguish the two observables and both parities.
The factors are cleared explicitly, so there is no accidental pole at n=2. -/
theorem parity_reductions {m H H1 H2 h h1:R}
    (bm:(2*m-1)*H1= -2*m*H)
    (bp:(2*m-3)*H2= -2*(m-1)*H1)
    (top:(2*m-1)*h= -H)
    (prev:(2*m-3)*h1= -H1)
    (d:2*m-1≠0) :
    (2*m-3)*(2*m-1)*(4*h-2*h1)= -12*(m-1)*H ∧
    (2*m-3)*(2*h-4*h1)= -6*H ∧
    (2*m-3)*(2*m-1)*(4*H+2*H1+2*H2)=4*(m-1)*(4*m-3)*H ∧
    (2*m-3)*(-2*H-2*H1-4*H2)= -2*(4*m-3)*H :=by
  have J:=Field.mul_inv_cancel d
  refine ⟨?_,?_,?_,?_⟩ <;> grind

end LQG.Phenomenology.TRTwoSitePowers
#print axioms LQG.Phenomenology.TRTwoSitePowers.vertical_mobius
#print axioms LQG.Phenomenology.TRTwoSitePowers.radical_cube
#print axioms LQG.Phenomenology.TRTwoSitePowers.parity_reductions
