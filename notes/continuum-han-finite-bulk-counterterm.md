[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The actual finite intensive counterterm

Unlike the preceding boundedness result, the finite bulk remainder now
has a unique limit and an explicit value. Work throughout with Han's
true signed model divided on each plaquette by its genuine F_A(1);
t fixed in the band with q=|eta(t)|>0; gamma any fixed real and all
physical periodic sides even. Write P_Z2(q) for relative center-flux
pressure PER SITE, so P_Z2(0)=0 (gauge entropy is not counted twice).
Set

 I₄ = ∫_[-π,π]^4 log(4 Σ_i sin²(k_i/2)) d⁴k/(2π)^4,
 c_K=1/(16π²), c_H=π²,
 B_γ = c_H^7 [4π/(1+γ²)]^(21/2) 82944^(−3/2).

Then
 lim_{m→∞} [p_m+15 log m]
 = log B_γ + 3 log c_K + (9/2)log(8π) − 3 I₄ + P_Z2(q).

The same limit holds for log Z_m(B)/V+15 log m in a fixed PHYSICAL
growing box since its pressure discrepancy per site tends to zero.
In particular, at the same t and cutoff the true per-site log ratio
of physical vacua at gamma₁ and gamma₂ goes to
−(21/2)log[(1+gamma₁²)/(1+gamma₂²)]. There is no dependence of q on
gamma. The unreduced raw convention adds 6 log F_A(1) exactly.
This is an intensive UV normalization; the finite, pressure-subtracted
shape factor Z(B) exp(−Vp_m) itself is NOT determined here.

## A seed large enough to see the finite part, small enough to control

Choose the periodic seed side L even with L=(log m)²+O(1), V=L⁴.
The signed transfer comparison in continuum-han-bounded-pressure.md
gives |log Z(seed)/V−p_m|=O(1/L), because the transverse cut
entropy density ≤C+O(log m/L) remains bounded through all enlargements.
The same seed lies in V≤κm, so signed and absolute totals are
exponentially relatively close. Better, one may restrict the absolute
integral of this seed to configurations in which ALL boost diameters
and all compact projective face distances are ≤C(log m)^5/sqrt(m):
the one-bad-mark bound divided by the true gauge-tree pocket is at most
 exp(−c(log m)^10 + O(V+(V/L)log m+log m)).
For these shrinking thresholds one uses the quadratic radial/angular
cost, not the fixed-δ exponent. Polynomial V=(log m)^8 makes this
negligible. The exact compact phase dressing of the seven boosts
preserves Haar and enlarges the compact tube threshold only by a
fixed factor. These estimates do NOT impose a global good tube on
the exponentially large physical torus.

Open the seed into the box of L vertices/side by removing the 4L³
wrap links and O(L³) wrap faces. Choose an interior graph tree T
including a tree of the boundary shell and all its vertices. Gauge T
to 1 exactly, rotating the boosts as permitted by invariance of their
Haar and the physical gauge Ward. On the good tube all NONwrap chords
are within poly(log m)/sqrt(m) of a unique center: their tree
paths close by plaquettes in the ordinary open cube. A uniform
polynomial filling bound suffices: each simple tree loop has length
≤O(V), sweep successively through four coordinates at distance ≤L.
This gives a filling with multiplicities of total magnitude O(LV).
For nonlinear SU(2) the projective boundary error is bounded by the
sum of its filling face distances using elementary path swaps.
Wrap holonomies themselves need not be near a common center.

On these nonwrap chords use normal charts
 U'_e=s_e exp(i z_e·σ/(2 sqrt(m))), s_e=±1,
and use y_{va}=sqrt(m)b_{va} on the positive boosts. Near either
compact center the NORMALIZED SU(2) Haar is
 c_K m^(−3/2)(1+O(|z_e|²/m)) d³z_e:
SU(2) is the unit S³ of volume 2π² and its polar angular radius is
half the physical rotation angle. The projected boost Haar is
 c_H m^(−3/2)(1+O(|y|²/m)) d³y, since the project's radial Haar is
4π³ sinh²r dr times a unit uniform axis law. Redundant axial
U(1)-angles have normalized mass one and leave the weights unchanged.
For every covered face the logarithm of the true absolute weight is
 N_{-,p}log q − |(dz)_p|²/8
 −(1+γ²)/4 Σ_{corners at p}|y_{v,b}−y_{v,a}|² + o(1),
with o(1) uniform PER FACE over any fixed polylog coordinate cutoff.
This is the actual original cutoff-occupation estimate and the
magnetic fundamental Hessian after exact Haar dressing, not a heat
kernel substitution. Paired center/boost errors are polynomial in
the cutoff divided by sqrt(m); q>0 keeps relative errors bounded.
Consequently the integral error in log per site is o(1).

### Upper and lower comparisons without assuming flat torus holonomies

Upper: wrap-face weights satisfy absolute value ≤1 exactly (a
normalized positive occupation average of bounded spin products).
Drop those faces and integrate wrap links with their normalized Haar.
On the open box all center-sign assignments on nonwrap chords with T
fixed correspond one-to-one to closed plaquette 2-cochains. Sum
their q-weights. Extend the nonwrap chord Gaussians from their
charts to all Euclidean space. Interior boost sites retain their
full pinned graph. At the boundary one may drop their nonnegative
quadratic boost terms, keeping the polylog good cutoff there; this
costs O(L³ log log m) in the logarithm after rescaling. Thus the
upper rate is the product of the FREE relative flux, free cubical
gauge Gaussian and the bulk boost Gaussian described below.

Lower: take all wrap links, and all non-T tangential links of the
boundary shell, in balls about +I of radius m^−1; set all shell
tree links to I by the same gauge. This costs at worst O(L³ log m)
in the log integral. The chords not removed are the cochains relative
to the boundary, modulo interior vertex gradients. Free interior
sign bits sum to all relative closed face configurations: both
H¹(cube,boundary) and H²(cube,boundary) vanish in dimension 4.
For the positive Z₂ gas the bulk log-density is unchanged by this
boundary condition (only O(L³) bounded energy or gauge constraints).
All wrap faces now have compact holonomy near +I independently of
bulk variables: their nonwrap tangents lie in the fixed shell.
Their boost leakage is included like any other face. Tangential
boundary normal-coordinate perturbations are O(m^−1/2) on the
rescaled scale, hence make o(1) per-face error even against polylog
interior coordinates. Include the genuine boost Gaussians on all
sites with polylog cutoff. Take the exact relative chord Gaussian
on a growing polylog chart; this loses only a vanishing fraction:
under its normalized law the curl d z per color has covariance
4P_{image d} of operator norm ≤4. Each tree chord is a linear
combination of those face curls with total coefficient magnitude ≤CLV
by the same finite box filling (bridge any collapsed shell endpoints
by their zero shell tree). Thus chord standard deviation ≤C L V.
At cutoff R_m=L^6 log m its tail over O(V) chords tends to zero.
The original Gaussian truncation needs no volume-uniform spectral gap,
and R_m^3/sqrt(m) still tends to zero. Absolute-integral lower plus
the actual seed sign control gives the same signed lower pressure.
Since L≫log m all the boundary costs per site vanish.

## Evaluation of the three factors

* Seven boosts/site: the true precision for one color is
  [(1+γ²)/2] L_red. Eigenvalues of the unpinned K_{2,2,2,2}
  Laplacian are 6 (mult.4), 8 (mult.3) and 0; pinning any one
  vertex gives determinant 6⁴8³/8=82944 (also checked as the literal
  7×7 determinant). Three Euclidean Gaussian integrals and the seven
  physical Haar constants give B_γ.
* Three independent angular colors: in either boundary problem let
  D denote the actual cubical curl on gauge-fixed chord coordinates.
  The angular integral is (8π)^(3n_chord/2) det(DᵀD)^(−3/2), times
  c_K^n_chord and m^(−3n_chord/2). The omitted gradient variables
  were exact Haar, not Gaussian determinants guessed from gauge fixing.
  In the open free box n_chord=3V+1−4L³, so n_chord/V→3; relative
  conditions change O(L³) edges/vertices only.
* To compute the gauge determinant, let Δ₀ be the vertex and Δ₁ the
  full cubical 1-form Hodge Laplacian. First gradients and coexact
  directions split, H¹=0, so the product of nonzero curl-Gram
  eigenvalues is det(Δ₁)/det'(Δ₀). Passing to chord coordinates
  divides by det(d₀,redᵀ d₀,red): the concatenation of the tree-rooted
  incidence columns and the standard chord columns has determinant
  ±1. Taking its Euclidean Gram determinant gives
  det(P_⊥ restricted to chord columns)=1/det(d₀,redᵀd₀,red).
  By the matrix-tree identity the latter incidence determinant is
  det'(Δ₀)/V in the free box, and simply det(Δ₀) in the grounded
  relative box. Hence log det(DᵀD)/V→(4−2)I₄ in both cases.
  Explicitly, tensorize the interval incidence complexes: interval
  vertex Laplacian eigenvalues are 4sin²(πj/(2L)) for j=0,…,L−1;
  the edge component omits j=0 in that direction. In relative
  boundary conditions replace L by L−1 and exchange which interval
  vertex/edge component carries the zero mode. Every 4D Laplacian
  component sums the four one-dimensional eigenvalues. The integrable
  logarithm at the origin gives the same Riemann-sum integral in all
  four edge components. A direct domination for the excluded low
  sector is O(δ⁴|log δ|)+o(1) by dyadic shells j/L≤δ, after removal
  of the exact scalar zero mode. This accounts for the −3 I₄ term.
* The remaining sign sum PER SITE is the small-activity center flux
  pressure P_Z2(q) (not the unconstrained independent-face pressure);
  by the verified activity range its cluster series converges.
  Its first terms are 4q^6+36q^10+O(q^12). The powers of m from
  boosts/chords total −21/2−9/2=−15 per site. The open/relative
  dimension discrepancies O(L³ log m)/V vanish.

For a scale check only, I₄≈1.99970764451731 from the convergent
one-dimensional integral ∫₀∞[e^(−s)−(e^(−2s)I₀(2s))⁴]ds/s.
The gamma-independent q=0 extrapolated constant is ≈18.9365945632;
q=0 itself was not covered by the uniform two-center argument.
Seminal cluster input and convention references in
continuum-han-center-gibbs-limit.md. Stock HanBulkGaussianCounterterm
8dd4bc20 verifies the actual pinned determinant and open counts, with
old physical magnetic jets and recent local Gaussian leaves. The
moving-seed and real determinant/pressure assembly are analytic, not
a fully kernel-checked scalar formula for the whole regulator.
