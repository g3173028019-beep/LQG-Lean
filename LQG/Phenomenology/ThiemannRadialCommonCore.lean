import Std

/-! # Original finite tape and the minimal Sturm–Liouville common core
In the genuine normalized Laguerre basis, X and X∂X are tridiagonal and
the gravitational H=−(X∂X)²−γ²X²/4 is pentadiagonal. The auxiliary
Laguerre number operator has eigenvalues n; integration by parts on
compact smooth tests then yields decay faster than n^(-j) for any j.
This leaf verifies the differential identity, five-diagonal stencil and
five-term graph-norm majorant used in the graph-core proof. -/
namespace LQG.Phenomenology.TRRadialCore
open Std Lean.Grind
section
variable {R:Type} [Field R]

/-- X times the second derivative of ue= X exp(−X/2)L(X), after
differentiating the product and multiplying through by 4 to avoid division.
Use the Laguerre equation at degree n−1 to get X u''=(X/4−n)u. -/
theorem auxiliary_number {X n L dL ddL:R}
    (lag:X*ddL+(2-X)*dL+(n-1)*L=0):
    4*X*X*ddL + (8*X-4*X*X)*dL + (X*X-4*X)*L =
        (X-4*n)*X*L:=by grind

/-- Local action of multiplication by X, and twice the dilation derivative,
when coefficients are evaluated at row n. Upper/lower links a,b are the
actual positive √(n(n±1)); at n=1 the absent link has b=0. -/
def Xrow (n a b lo mid hi:R):R:=2*n*mid-b*lo-a*hi
def Drow (a b lo hi:R):R:=b*lo-a*hi

/-- Composition of the true three-point matrices, including the drift via
D². g=γ², so the result is exactly 4 Θ/(12πG), not the Euclidean term
alone. The resulting entries coincide with the independent original
integer checks after exterior square-root volume normalization. -/
theorem pentadiagonal (g n a b al bl ff f m h hh:R) (pa:a*a=n*(n+1))
    (pb:b*b=n*(n-1)):
    -(Drow a b (Drow b bl ff m) (Drow al a m hh)) -
      g*(Xrow n a b (Xrow (n-1) b bl ff f m) (Xrow n a b f m h)
                            (Xrow (n+1) al a m h hh)) =
       -(1+g)*b*bl*ff + g*(4*n-2)*b*f
       + 2*(1-3*g)*n*n*m + g*(4*n+2)*a*h -(1+g)*a*al*hh :=by
  unfold Xrow Drow;grind
end

section
variable {R:Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem sq (x:R):0≤x*x:=by
  have h:=OrderedRing.sq_nonneg (a:=x);rwa [Semiring.pow_two] at h

/-- Exact five-term estimate used after substituting actual stencil weights.
No statement that all sequences are in the domain of H. -/
theorem five_bound (a b c d e:R):
    (a+b+c+d+e)*(a+b+c+d+e) ≤ 5*(a*a+b*b+c*c+d*d+e*e):=by
  have h1:=sq (a-b);have h2:=sq (a-c);have h3:=sq (a-d);have h4:=sq (a-e)
  have h5:=sq (b-c);have h6:=sq (b-d);have h7:=sq (b-e)
  have h8:=sq (c-d);have h9:=sq (c-e);have h10:=sq (d-e)
  grind
end
end LQG.Phenomenology.TRRadialCore
#print axioms LQG.Phenomenology.TRRadialCore.auxiliary_number
#print axioms LQG.Phenomenology.TRRadialCore.pentadiagonal
#print axioms LQG.Phenomenology.TRRadialCore.five_bound
