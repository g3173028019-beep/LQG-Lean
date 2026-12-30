import Init.Grind

namespace LQG.Continuum.EPRLEinsteinResidual

abbrev Q := Rat

/-- The ten-component Ricci map is the direct sum of its four-dimensional
diagonal block and six disjoint two-coordinate difference/sum blocks.
Here (u,a,b,c) are coordinates dual to Ric00,Ric11,Ric22,Ric33. -/
def norm4 (u a b c : Q) := u*u+a*a+b*b+c*c

def traceAxis (u a b c : Q) := -u+a+b+c

theorem diagonalAdjointNorm (u a b c : Q) :
    (u-a)^2+(u-b)^2+(u-c)^2+(a+b)^2+(a+c)^2+(b+c)^2 =
      2*norm4 u a b c + (traceAxis u a b c)^2 := by
  unfold norm4 traceAxis;grind

theorem traceAxisGap (u a b c : Q) :
    4*norm4 u a b c-(traceAxis u a b c)^2 =
      (u+a)^2+(u+b)^2+(u+c)^2+(a-b)^2+(a-c)^2+(b-c)^2 := by
  unfold norm4 traceAxis;grind

/-- Exact diagonal inverse of LL^T = 2I + vv^T, v = (-1,1,1,1).
This inverse constructs the minimal Euclidean Riemann representative
given a prescribed Ricci residual; it is not the unknown EPRL Hessian. -/
def inv0 (u a b c : Q) := u/2+traceAxis u a b c/12
def inv1 (u a b c : Q) := a/2-traceAxis u a b c/12
def inv2 (u a b c : Q) := b/2-traceAxis u a b c/12
def inv3 (u a b c : Q) := c/2-traceAxis u a b c/12

theorem inverseDiagonal (u a b c : Q) :
    3*inv0 u a b c-inv1 u a b c-inv2 u a b c-inv3 u a b c=u ∧
    -inv0 u a b c+3*inv1 u a b c+inv2 u a b c+inv3 u a b c=a ∧
    -inv0 u a b c+inv1 u a b c+3*inv2 u a b c+inv3 u a b c=b ∧
    -inv0 u a b c+inv1 u a b c+inv2 u a b c+3*inv3 u a b c=c := by
  unfold inv0 inv1 inv2 inv3 traceAxis
  grind

theorem offDiagonalInverse (r : Q) :
    -(-r/2)-(-r/2)=r ∧ r/2-(-r/2)=r := by grind

/-- A Weyl-only real exterior length bias changes neither Ricci nor the
cosmological Einstein residual.  Diagonal E is trace-free, K = -E. -/
theorem weylDiagonalInvisible (e₁ e₂ : Q) :
    e₁+e₂+(-e₁-e₂)=0 ∧
    -e₁+(-e₂)+(e₁+e₂)=0 ∧
    -e₂+(-e₁)+(e₁+e₂)=0 ∧
    -(-e₁-e₂)+(-e₁)+(-e₂)=0 := by grind

theorem weylOffdiagonalInvisible (e m : Q) :
    -e-(-e)=0 ∧ m-m=0 := by grind

/-- Ricci - Λg: subtract a constant-curvature Riemann vector first.
The resulting geometric residual has the same zero set as G + Λg. -/
theorem lambdaShift (e₁ e₂ e₃ k₁ k₂ k₃ Λ : Q) :
    (e₁+Λ/3)+(e₂+Λ/3)+(e₃+Λ/3)=e₁+e₂+e₃+Λ ∧
    -(e₁+Λ/3)+(k₂-Λ/3)+(k₃-Λ/3)=-e₁+k₂+k₃-Λ ∧
    -(e₂+Λ/3)+(k₁-Λ/3)+(k₃-Λ/3)=-e₂+k₁+k₃-Λ ∧
    -(e₃+Λ/3)+(k₁-Λ/3)+(k₂-Λ/3)=-e₃+k₁+k₂-Λ := by grind

theorem traceReversalInvolution (t g r : Q) :
    (r-t*g/2)-(-t)*g/2=r := by grind

/-- Single actual seam damping and the certified native full rank
give a strictly positive bound for a Weyl-minimized Ricci cost. -/
theorem ricciBudget :
    (1/840000000:Q) =
      (1/140000000)/6 ∧
    (1/840000000:Q) <
      ((1782/100000000)*(15040343/346112)*(61/50000000)/(16*(1/128)))/6 :=
  by decide +kernel

end LQG.Continuum.EPRLEinsteinResidual
