[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual nonuniform boundary gravity and nonzero second-order clock feedback on the entire fine-circle tower
The earlier n=4 equatorial-edge test broke the circle symmetry at
finite amplitude while holding independent slanted boundary diagonals
fixed. That prescription is not a uniformly smooth boundary family on
a thin circle. Here we instead give a physically markable inhomogeneous
circumference source on every resolution, keep all 2n interior lengths
free, and take limits of their actual linear and quadratic responses.
The order of limits is Taylor coefficients at zero source, then
refinement. The fixed three-dimensional base is still the nontrivial
coarse bipyramid. No common finite amplitude radius or general smooth
four-dimensional spacetime limit is inferred.

## A source on genuine boundary edges, compatible on shared sheets
Set d=1/n and p₀=.02. On circle segment j set p_j=p₀+u f((j+1/2)d)
where f is real smooth, unit-periodic. The vertical lengths are d
at the two apices and d(1−p_j) at each equator vertex. Keep the
horizontal boundary squares fixed at B_AC=−3+d²p₀²/4, B_CC=3.
For each slanted boundary edge prescribe its actual prismatic square
B_ij+d² L_i L_j with L_A=L_B=1, L_C=1−p_j. All cells share identical
intrinsic horizontal boundary lengths on a common sheet. The local
ratio of equatorial segment length to apex segment length is observable.
For a discrete cosine with m≠0 the total equatorial circumference is
unchanged; replacing it by its *mean* would therefore erase this source.

At equal horizontal interior proper clocks l_j=l_(j+1)=l, the true
slanted equation is solved by b=−l²+d², independently of p_j. The
single-segment formula from the one-Killing note holds with centre
base b_AC=−3+d²(p₀²−p_j²)/4 in place of −3. Denote the resulting
total uniform clock gradient by F_n(l,p); fixed base Riemannian/angle
data elsewhere are unchanged. It tends analytically, with all its finite
parameter derivatives near the two roots, to
 F(l,p)=δ(l)+p A(l),   r²=l²/4−3, T=sqrt(3/(l²−15)),
 δ=2π−6 atan T,  A=6[1/2+l²/(8r²)]T.
The two degenerate/near-null causal chambers are excluded as before.

The two end-clock gradients of each segment are EQUAL along their
diagonal, despite the positive-direction diagonal of the staircase.
Indeed under equal clocks the two horizontal AB-C hinges have the
same external turn and proper-area derivative; the two halves of the
vertical rectangular AB hinge have identical horizontal-side derivatives,
and its diagonal row is zero. No other curved hinge has a varied area.
Use the intrinsic action for a segment with its two exterior time/space
cut terms, which glue back to the bulk action; any alternative local
boundary allocation cancels upon gluing. Thus the mixed partials of
either endpoint with respect to p are both F_n,p/(2n). There is no
undetermined derivative-of-source term. In particular it would be
incorrect to insert a scalar proxy whose source was chosen to fit this.

## The thin-slice coefficient simplifies, before going on shell
Let t_n=2P_nQ_n/G_n be the TRUE nonconstant raw bulk shear coefficient
from the preceding full Hessian analysis and m(l,p)=lim t_n/n.
We can now give it in closed form even OFF the stationary branch:
 m=(δ+A)/(8l).
Here the factors from the source-independent tetrahedra and the
deficit part are separately fixed. In the regular barycentric
calculation of continuum-regge-killing-fine-determinant.md, a face
with zero or two repeated-vertex vertical normals contributes zero
to the limiting angular dyad. With exactly one, its surviving value is
z_i wᵀ H r_j, where z_j=0. The faces contributing to a physical AB
variation then all project to the same base AB-C triangle and their
log-area-squared derivative is −1/l²−1/(4r²). Summing over the four
original staircase simplices and three sectors gives the two equal
mixed entries −3e(4r²+l²)/(64 h l r²), with e the ring edge and h
the altitude sqrt(r²−e²/4). The diagonal entry is minus twice this.
Since T=e/(2h), the mixed coefficient is −A/(8l). The original
vertical deficit-area Hessian adds exactly −δ/(8l) to each. Therefore
P_n/n and Q_n/n both tend to −m and G_n/n to 2m; they were NOT
assumed equal before this calculation. Analyticity in d² on common
shape neighborhoods proves derivative convergence as well. On shell
m=(1−p) A/(8l)>0.

## First and second physical response
Take a Fourier cosine of fixed integer frequency k≥1. On a uniform
background the actual Hessian in proper l-coordinates, including the
coordinate acceleration if l is momentarily off shell, has Fourier
eigenvalue
 [F_n,l + 4 n l² t_n(1−cos θ)]/n,   θ=2πk/n .
The angular source row is F_n,p cos(θ/2)/n measured at slice j.
The resulting actual proper-clock sinusoid, after solving the free
diagonals and every interior row, has limit
 χ_k=−A / D_k,   D_k=F_l+8π² k² l² m .
For k=0 it gives instead χ_0=−A/F_l, opposite signs on the two
branches. In fact for arbitrary smooth periodic f the full linear
clock field converges (uniformly) to the unique periodic solution
 −2l² m q'' + F_l q = −A f .
Reason: the true n-grid symbol above, after multiplication by n, is
bounded below in absolute value by c(1+min(k,n−k)^2) on either
branch, using the previously certified nonzero uniform mass and
positive first nonconstant-mode margin. Sampled smooth f has summable
Fourier tails (including aliases), so fixed-mode convergence implies
uniform convergence by a tail bound. This is a true Jacobi equation
in the marked spatial circle direction, not physical-time turbulence.

A zero-mean force can nevertheless shift the MEAN at second order.
For a real unit-amplitude cosine, constrain the mean of the *proper*
clocks to a temporary nearby l, not the mean of their squares. The
other local directions are stationary at the uniform geometry for
u=0 even off shell, and their nonzero Hessian permits their actual
elimination at each fine n. The second derivative of the reduced
action in u is the mean cosine weight one half times
 I_n,pp(l,p₀) − (F_n,p)^2 cos²(θ/2)/
                     [F_n,l+4n l²t_n(1−cos θ)] .
The first term is the true uniform action's p derivative: the
microscopic source is imposed on one full segment at a time; its
pure second partial is local prior to field relaxation. Any term
depending only on prescribed boundary data drops on differentiating
in l. Releasing the mean clock gives
 [u²] mean(l_j) →
 −[F_pp−∂_l(A²/D_k)]/(4F_l)= ∂_l(A²/D_k)/(4F_l).
For this genuine circumference control F_pp=0 in the circle limit;
setting the unknown clock perturbations to zero would miss the entire
effect. No uniform nonlinear all-harmonic solution estimate at fixed u
is needed or claimed for this Taylor coefficient.

At k=1 the short branch χ₁=−.02704385481…, mean quadratic coefficient
+.61211644873…; the long branch χ₁=−.02608804004…, mean quadratic
coefficient −.26867558119… . Hence two different genuine fillings
react to the same zero-mean *continuum physical boundary input* with
opposite changes in mean proper time, even under arbitrarily fine circle
subdivision. These are not extrapolations of the other finite-n source.
At large physical mode number, χ_k~−1/[π² k² l(1−p)]. This coefficient
also follows directly from the independently determined true local
action normalization.

Verification: continuum-regge-killing-coarse-symbol.py e95da9e3…
sums the actual leading sparse angular terms at arbitrary l,e,h,L_C,
verifies all three resulting rational identities, and encloses the
elementary response/feedback formulas at the two limiter roots: the
mean coefficients belong to (.61211643,.61211647) and
(−.26867559,−.26867557). ReggeKillingInhomogeneousResponse.lean
bcd3b8c7… checks the stated shell-mass and Schur algebra. The compact
spectral limit and nonlinear mean-adjoint argument are analytical.
