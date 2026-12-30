[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A true linear response measurement down the extremal electric throat

The nonlinear charged data select a real Regge–Maxwell stationary
metric (continuum-regge-charged-throat.md). Hold EVERY finite face
electric flux fixed and perturb the imposed boundary conformal data.
The static susceptibility is then the true Hessian of the solved
finite geometric energy, not a wave equation superposed by hand.
On puncture-excluding annuli it converges to
   [−8Δ+6|L|²/y⁴]w=0.
For the extremal RN y²=1+M/r, |L|=M/r², the fractional physical
area response in input angular mode l decays toward the infinite
throat with exponent ν_l/M in inward proper distance,
 ν_l=sqrt(l(l+1)+1).
The whole static solution and its external-source-to-inner-throat
coefficient can be evaluated; the monopole is suppressed as well.
This is neither dynamical relaxation nor an assertion about
quasinormal frequencies or extremal horizon time evolution.

## An independently kernel-evaluated physical Regge stiffness

For clarity the flat geometric Jacobian underlying the nonlinear
existence and susceptibility can now be verified directly by each
actual tetrahedral dihedral, independently of citing the circumcentric
variation theorem. For a unit Freudenthal tetra in chain coordinates
the vertices are 0, e₁, e₁+e₂, (1,1,1) and the barycentric covectors
are −e₁,e₁−e₂,e₂−e₃,e₃. For a unit site source f_m and variation
g=I+τ H, the six linear equations are
 v_ijᵀ H v_ij=(f_i+f_j)|v_ij|².
The leaf evaluates all 24 (six edges times four independent unit
sources). For actual complementary face normals n_k,n_l, put
s=n_k·n_l, h_ab=n_aᵀH n_b. The dihedral interior angle satisfies
cos β=−s/sqrt(s_kk s_ll), with contravariant metric for the covectors.
As ds=−h_kl, differentiation gives
 l_ij dβ_ij=−h_kl+(s/2)(h_kk/s_kk+h_ll/s_ll).
Here the factor cancels only because s_kk s_ll−s²=l_ij² with both
length and Gram determinant strictly positive; all six are verified.
At the actual flat full star all deficits are zero, so dK_i has only
the −½ sum of l_ij dβ_ij terms. The exact 4×4 contribution of ONE
chain tetra to this derivative, times 4, in vertex order is
     [ 1,−1, 0, 0 ]
     [−1, 3,−2, 0 ]
     [ 0,−2, 3,−1 ]
     [ 0, 0,−1, 1 ].
In particular no artificial stiffness on the face/body diagonals is
present EVEN before all tetra have been assembled. For each positive
axial edge, the chain contains it twice in each of its first, middle
and last positions among the neighbor cubes (permutation of the
other two axes and uniquely determined chain base); the sum of the
edge weights is 2(1/4+1/2+1/4)=2. With pitch h this gives
 dK_i[f]=2h Σ_{j axial neighbor}(f_i−f_j).
The full marked matrix and edge incidence, not just a continuum
Laplacian normalization, have direct kernel receipt 52f5bccf.

## True finite linearization and geometric readout

On any fixed cubical annulus the actual finite Dirichlet critical point
y_h remains strictly coercive in the previous proof. The finite
implicit function theorem therefore supplies its derivative w_h for
any small smooth variation of boundary factors, fixed fluxes. Its
interior equations are H_h(y_h) w_h=0 with the corresponding boundary
data. For smooth background y and smooth solution w on this annulus,
use the boundary samples of w. Differentiating the established true
local gravity+matter star expansion along y+c w shows
 H_h(y_sample) w_sample=O(h⁵) per free site: leading coefficient is
 precisely h³(−8Δw+6|L|²w/y⁴). The Jacobian evaluated at solved y_h
differs, in forms on zero-boundary tests, by O(h^{1/2}) in the
discrete H¹ norm as follows. Its off-diagonal differences are
O(h^{5/2}) or better since the local gravitational Hess depends on
ratios, with O(h^{3/2}) site-factor errors. The gravitational row
sum difference is O(h^{7/2}) by the Euler homogeneity cancellation
already proved. Maxwell row/edge differences are O(h^{9/2}).
Summing the difference components with bounded chain overlap and
the row sums with the h³ mass norm proves the claimed form bound;
for inhomogeneous smooth w include its L² mass in that norm. Pairing
against w_h−w_sample, which has zero boundary values, coercivity and
the O(h⁵) sampling residual therefore give
 ||D_h(w_h−w_sample)||₂=O(h^{1/2}).
No derivatives of an unproved rate of convergence of nonlinear
solutions have been taken. The arbitrary tested annulus can use
the explicit regular w below as boundary data on *both* cuts. This
is not a claim about unique boundary conditions for unrelated data
at the puncture.

The factors themselves are recoverable from actual length ratios
on each triangle as before. More geometrically, on any fixed
interior sphere the fractional area density variation of g_h(y_h)
converges in L² of the sphere to 4w/y. To see this, the affine
nodal interpolant of w_h converges in H¹ of the domain and therefore
in L² trace on the interior sphere. On a tetra the metric derivative
differs from the uniform-scaling derivative at its interpolated
value by O(h |I_h w_h|+h|∇I_h w_h|), with constants controlled by
shape regularity, solved ratios=1+O(h), and bounded base fields.
The h-gradient term has vanishing L² trace: the sphere area in each
cut tetra is ≤C h² while ∇I_h w_h is cellwise constant, giving its
squared trace after multiplying by h² bounded by C h times the bulk
gradient norm squared. The base-area distortion tends to one. Thus
both geometric angular readout and operator response hold, not a
replacement of the solution by a continuum wave.

## Exact all-l static channel in RN

For an applied Y_l write w=W_l(r)Y_l, l≥0, on y²=1+M/r. At fixed
charge the separated ODE is
 (r² W_l')'=[l(l+1)+3M²/(4(r+M)²)]W_l .
The indicial roots at the inner end are −1/2±ν_l. Only the plus one
has finite radial response energy ∫[r²W'²+(l(l+1)+3M²/(4(r+M)²))W²]dr
near zero; the regular branch is positive and increasing outwards
when its initial coefficient is positive (the radial equation in
divergence form precludes a first zero). Normalize the applied
multipole by W_l~(r/M)^l at infinity. For l>0 this is a tidal
boundary-source normalization, NOT an asymptotically flat finite-energy
perturbation on all of space. On finite physical shells it represents
bounded and prescribed Dirichlet data.

Set x=r/(r+M), p=ν_l−1/2. Then
 x² W_xx+2xW_x−[l(l+1)/(1−x)²+3/4]W=0.
Insert W=x^p(1−x)^(-l)F. The hypergeometric coefficients are
 a=ν_l−l−1, b=ν_l−l+1, c=2ν_l+1, c−a−b=2l+1.
The regular solution, with exactly the chosen normalization, is
 W_l=T_l x^{ν_l−1/2}(1−x)^{-l} ₂F₁(a,b;c;x),
 T_l=Γ(ν_l+l+2)Γ(ν_l+l)/[Γ(2ν_l+1)Γ(2l+1)].
Indeed Gauss' beta integral gives F(1)=1/T_l, with b>0,c−b>0 and
c−a−b>0; at zero F(0)=1. Since y=x^(−1/2), the physical fractional
area mode at small r is 4W_l/y~4T_l(r/M)^ν_l. Proper inward distance
from a fixed sphere is (r₀−r)+M log(r₀/r), yielding the stated
exponent. For l=0 the numerator parameter a=0, T₀=1, W₀=√x=1/y.
This also follows by varying the exact family y_c²=c+M/r at fixed
physical flux (normalized derivative 2∂_c y_c); the complete
fractional area response is exactly 4r/(r+M). It is nonzero at every
finite sphere but dies exponentially far down the end.

All statements approaching r=0 first compare true Regge response on
fixed smooth annuli and then exhaust them (or choose a sufficiently
fine linked diagonal); no uniform h/r rate has been used. Stock
21a5c78b checks indicial roots, monopole identity and full Gauss
parameters; 52f5bccf checks the true finite dihedral Jacobian. The
nonlinear Hessian, PDE, special function and trace joins are analytic.
