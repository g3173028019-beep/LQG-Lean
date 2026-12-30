[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Both classical square-length fillings survive. Their one-loop interference does not survive fine-circle refinement with flat raw measure.
This answers a different question from the determinant-cancelling
four-source contrast in continuum-regge-graviton-box-contrast.md.
Here the sources are IDENTICAL, while the two curved saddles are
different, so their fluctuation determinants need not cancel. At 2%
equatorial contraction and four circle layers their contrast was about
2.07%. This note establishes an all-n asymptotic from the actual
four-simplex Hessians, not an extrapolation from four and eight layers.

**Result.** Both full four-dimensional stationary points are isolated
on every sufficiently fine circle: one has index one, the other zero.
Using Lebesgue density on all 2n original interior squared lengths,
and equal local cutoffs at the two roots, their upper/lower leading
stationary-phase amplitude ratio is
 R_n=C B^n(1+O(1/n)),  C∈(1.5368642,1.5368644),
 B∈(2.8141234,2.8141236).
Consequently the true two-branch semiclassical interference visibility
2R_n/(1+R_n²) decreases exponentially to zero, although the original
action difference tends to a NONzero constant and neither solution
degenerates. A multiplicative normalization shared by both saddles
cannot change this. This concerns semiclassical coefficients (large
Λ first, then n): we do not assert a controlled simultaneous quantum
limit at fixed ℏ. No uncut EPRL amplitude or uniqueness of physical
quantization measure is implied.

## Taking the thin-prism limit before computing the determinant
Let h=1/n,s=h². The full local matrix entries of the previous note
are denoted P_n,Q_n,G_n (two mixed terms and the slanted diagonal
mass); they are not to be mistaken for a continuum scalar field Hessian.
All entries of hK_n have analytic extensions at s=0 near each limiting
nondegenerate solution. Here is how the apparent inverse Gram singularities
are removed. For each of the four staircase simplices of one base
tetrahedron, form its nonsingular 4x4 row edge matrix T in coordinates
(t,x,z,Y), Y=(2j−1)L_i/2, without the small h in the last coordinate.
The physical inverse vertex Gram is
 Q+wwᵀ/s, Q=T^(−T) diag(−1,1,1,0) T^(−1), w=T^(−T)e_Y.
If vertex j in the base order is repeated, then the scaled vertical
edge from that vertex in its lower sheet to its upper one gives
w explicitly: its two node coefficients are −1/L_j, +1/L_j, converted
to the four independent edge basis by omitting vertex 0. In particular
wᵀ H_d w=0 for EVERY one of the three free squared-edge metric
variations H_d, since the short vertical fibre length is boundary data.

For the barycentric normal N_i put r_i=N_i Q, z_i=N_i w; only the
two repeated vertices have nonzero z_i. In inverse-metric coordinates
ν_i=r_i+z_i wᵀ/s, m_ij=N_i Q N_jᵀ+z_i z_j/s. Hence
 s ν_i H_d ν_jᵀ
 =z_i wᵀH_d r_jᵀ+z_j r_i H_d w+s r_i H_d r_jᵀ .
The angular Schlaefli dyad sE is analytic:
 sE_ij=sν_i H_dν_jᵀ−(m_ij/m_ii)sν_i H_dν_iᵀ/2
                         −(m_ij/m_jj)sν_j H_dν_jᵀ/2.
When z_i≠0 its first ratio at zero is z_j/z_i; when z_i=0 the
identically common factor s cancels and the ratio is simply
(N_i Q N_jᵀ)/(N_i Q N_iᵀ). The nonzero denominators for the contributing
timelike hinges are certified in the included calculation.

The remaining Schlaefli dyad is the dimensionless face factor
δ log(A_triangle²). On a triangle projecting to three distinct base
vertices it is a rational Heron derivative with nonzero leading
denominator. On either central vertical rectangle triangle the
derivative is exactly −1/l² for its horizontal raw square, zero
for the true diagonal raw square. Thus no extra negative power
of s occurs. The four-volume factor sqrt(|det g|)/4 is precisely
h l sqrt(3) sqrt(l²/4−15/4) L_j/4. Consequently h times the
Schlaefli Hessian is regular and its exact limit follows by the
substitutions above. For δ d²A the two vertical triangles contribute
in their horizontal/diagonal subspace, after multiplication by h,
 δ/(8l) times [[1,−1],[−1,1]], plus −s δ/(8l³) in the horizontal
diagonal. Horizontal true internal AB-C deficit is O(h), so its
weighted area Hessian contributes to hK only at O(s). These formulas
give the regularization independently per simplex/hinge, BEFORE
numerical evaluation. There is no fit to any sample of very thin cells.

E.g. shorter branch has P_n/n,Q_n/n→about −3.42796893 each,
G_n/n→6.85593786, while the longer has −1.21813025,−1.21813025,
2.43626049. At the limiting caustic they instead approach about
−1.84566,−1.84566,3.69131. Equality of the two mixed values is not
assumed. All three limits are enclosed independently by raw angle/area
contractions at interval-enclosed clocks. The actual l_n and p_c(s)
are analytic in s with the fold or branch implicit constructions from
the preceding notes. Thus P_n/n=u+O(n^−2), Q_n/n=v+O(n^−2), G_n/n=g+
O(n^−2) at each case, with u,v<0, g>0.

## All unsuppressed low circle harmonics and the exponential factor
Let t_n=2P_n Q_n/G_n and m_n=F_l/(4n l_n²) on a stationary root;
write t=2uv/g, c=F_l(l_infty,p,0)/(4l_infty²).
The complete second mass at Fourier mode j is
 m_n+t_n[1−cos(2πj/n)].
At the short root c<0 and c+2π²t>0, both strictly enclosed. Thus
even the first nonconstant harmonics remain positive eventually,
while the homogeneous mode remains negative. At the long root
c>0. At the actual coalescence p_c(s), m_n=0 exactly. The other
nonconstant modes and the uniform slanted-diagonal direction remain
positive on any sufficiently fine finite circle. This extends the
full local Airy classification to all fine n, giving an at-fold
power Λ^(−(2n−1)/2−1/3) when n is fixed first. It does not furnish
a uniform stationary-phase expansion in the growing dimension.

The exact real full determinant is
 det H_n = G_n^n product_(j=0..n−1) [m_n+t_n(1−cos(2πj/n))]
         =2(P_n Q_n)^n [T_n(1+m_n/t_n)−1].
The polynomial identity follows by factoring the reciprocal roots
of z²−2xz+1 over the n circle characters, or from the Chebyshev
discriminant of the cyclic second-difference equation. Both real
sine/cosine modes are present; dropping one would change the exponent.
At the positive root the bracket tends to cosh(sqrt(2c/t))−1>0.
At the negative root its absolute value tends to 1−cos(sqrt(−2c/t))>0
because the first harmonic has strictly positive mass. Errors in this
factor are O(1/n²). Meanwhile (P_n Q_n)^n =
 n^(2n) (uv)^n (1+O(1/n)).
Taking the square roots of the ratio of the ABSOLUTE determinants
gives the constants quoted above. The exponentially largest effect is
not the single negative clock mode: it comes from all the other
circle harmonics in the two distinct curved geometries.

For comparison, replacing d(|length|²) at every free edge by the equally
simple positive proper-length measure d|length| changes the exponential
base by (l_-/l_+)²≈0.97189 (n horizontal, n slanted timelike edges,
the latter approach the corresponding l). The corrected base is
still greater than 2.7; it is not a general measure-independence
statement for measures with local simplex-volume or curvature factors.
A determinant-cancelling observable comparing *one* stationary
geometry across different sources is therefore physically inequivalent
to this two-geometry interference experiment.

Source continuum-regge-killing-fine-det.py bfa750fa… outwardly
encloses the finite limiting raw contractions after the analytic
regularization and checks the sign of the first excited mode. The
all-orders-in-n reciprocal-root trace recurrence is kernel-checked
in ReggeKillingCycleDeterminant.lean 1b66edeb…. The remaining
analytic asymptotic and source-specific measure are as described.
