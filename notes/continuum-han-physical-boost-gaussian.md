[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual scaled boost fluctuations: independent Gaussian stars in signed W/Z

This is a nontrivial readout beyond "the boosts shrink." In the true
physical growing box take any fixed finite set of vertices. In the
pinned site's normal coordinates write B_a=exp(b_a·σ/2) as a positive
SL(2,C) matrix, with |b_a| equal to the hyperbolic rapidity from the
origin and b_0=0. The 21-vector y_v=(sqrt(m)b_1,...,sqrt(m)b_7)
has a unique NONDEGENERATE local law:

   (y_v : v in S)  →  product_{v in S} N(0,Σ_γ),
   Σ_γ = [2/(1+γ²)] L_red^{-1} ⊗ I₃,

where L_red is the pinned Laplacian of the actual 24-corner
K_{2,2,2,2} link, not the identity or a fitted mass. This is the
ORIGINAL normalized signed ensemble on the exponentially large
physical box. The estimate is in local total variation, at most
C_S (log m)^3/sqrt(m) for large m. One may include an arbitrary
bounded fixed-patch spectator on *dressed* compact links and boosts
away from S. In particular no nonvanishing mean was fitted to the
raw boost data. This result does not assert temporal propagation,
a continuum graviton, or a curvature limit at fixed physical radius.

**Why the coherent γ phase must be removed from the naive Hessian.**
Work in the actual forward spin-matrix convention giving readSpin.
For an incoming/outgoing half-slot pair at a site, the compressed
relative boost block C_{ab} is the compression of B_a^{-1}B_b.
Let K_a be the SU(2) rotation with the same first-order compact
action as the physical boost: when its axial magnetic slope is
+iγ(n/2−k), K_a=exp(iγ b_a·σ/2). In the equivalent inverse/conjugated
wedge convention invert the phase at the same time. At fundamental
spin define E_{ab}=K_a C_{ab} K_b^{-1} using spin matrices. Then

 E_{ab}(0)=I,          dE_{ab}(0)=0,
 Re tr(E_{ab})/2=1−(1+γ²)|b_b−b_a|²/4 + O((|b_a|+|b_b|)^3).

The first identity and slope are measured by BoostPhysicalJets:
the axial spin-half compression has derivative iγ(1/2−k) and its
second derivative minus the velocity squared is −(1+γ²)/2 in
BOTH magnetic components. For arbitrary independent b_a,b_b, the
first-order relative rapidity is b_b−b_a. Other second-order terms
in exponential coordinates are Lie-algebra generators or compact
commutators of traceless generators and contribute zero to the
real trace. Equivalently the Hessian of the real trace at its
identity maximum is evaluated on that relative tangent, with the
coherent rotation removed. All spin-half entries are C³ with
uniform local derivative bounds by the real CP¹ compression charts;
this does not demand high-spin uniform third derivatives.

Change the true compact integration variable on each physical link
v→w to U'_e=K_{v,e} U_e K_{w,bar e}^{-1}; reversing it gives exactly
its inverse. For ANY fixed boosts this is an independent left/right
Haar translation, with EXACT unit Jacobian at finite m. In the
cyclic matrix word the earlier formula C_{ab}=K_a^{-1}E_{ab}K_b
puts all rotations on the links so it is exactly tr Π E_{ab} U'_e.
It is the original four-corner word, not a deformation of the
regulator. For higher spins the same rewriting uses π_n(K), so
center tags and the cap formula stay exact. The point of this change
is that every FIRST derivative of a residual fundamental corner
in boost variables now vanishes identically at zero. Fixing the
original instead of dressed U leads to the different single-site
conditional precision [(2+3γ²)/4]L_red, since the coherent
fundamental phase-square adds γ²/4 per corner. That raw conditioning
has a random conditional center; using it as the UNCONDITIONAL
boost covariance would be an error.

**Conditional integral with error control.** Freeze all original
boosts except at one site v and all dressed links. Consider the
exterior good set: every other boost on its 24 incident faces has
size ≤log m/sqrt(m), and each of those dressed compact plaquettes
has projective distance to its nearest center ≤log m/sqrt(m)
(up to a fixed numerical factor). In the original variables, its
complement has local signed variation O_A(m^−A) for all A from
continuum-han-bounded-pressure.md: by bi-invariance the dressed
distance is at most the original one plus Cγ times the participating
boost diameters. Norm on a common fixed enlarged patch is essential.

On this good exterior retain |y_v|≤R log m for large fixed R.
For each incident face with compact sign σ, the ratio of its
full all-species amplitude to |τ₁|^m equals its actual nonzero
central coefficient (1 or chi_m) plus O_{R,γ}((log m)^2/m), by
the true occupation argument in continuum-han-center-heat-bath.md.
Across the whole restricted conditional integral its sign is constant;
because q>0 all these errors are small RELATIVE to their respective
coefficients. Here the compact sign before/after dressing agrees: all
undressed links differ from dressed ones by O_γ(log m/sqrt(m)) so
both faces are near the identical SU(2) center. A fixed number of
neighbor sites suffices. Taylor expand the fundamental log row as
a function of the local b_v around zero with the exterior fixed.
No first-order term survives since E'(0)=0. Its Hessian differs from
the center-background one by O(log m/sqrt(m)): the neighboring
E blocks differ from I by O((log m)^2/m), and the centered cyclic
dressed compact holonomy differs from I by O(log m/sqrt(m)).
Conjugation by arbitrary compact partial transports preserves scalar
traces. Thus uniformly on this cutoff (up to an exterior-only
constant) the conditional log amplitude is

  −(1+γ²)/4 Σ_{24 real edges (a,b)} |y_b−y_a|²
           +O_R((log m)^3/sqrt(m)).

The seven polar Haar densities in normal coordinates contribute
a constant times 1+O_R((log m)^2/m). The resulting quadratic is
strictly positive on the pinned 21-vector. To justify normalization,
integrating the good lower over |y_v|≤1 costs at worst
c_t m^{-21/2} exp(−C(log m)^2) before canceling the exterior
fundamental prefactors. On |y_v|>R log m the signed conditional
integral in absolute value is bounded by C times the integrable
one-site 24-edge cap times a radial suppression ≤exp(−cR²(log m)^2)
until D=1 and exp(−cm) thereafter. Products outside these 24 faces
are common factors. Choose R sufficiently large; even after dividing
by the stated lower, the discarded part is O_A(m^−A). The Gaussian
tail obeys the same. The two normalized conditional integrals thus
differ on all bounded tests by at most C(log m)^3/sqrt(m).

Back in the whole signed measure, compare integrals first on this
invariant good exterior by conditioning. Pointwise errors are bounded
functions of the *local* exterior after conditioning, so are
controlled by its bounded LOCAL signed total variation; no global
|W|/Z hypothesis. On bad exteriors control both original and
Gaussian-replaced tests using the same local tail estimate, without
ever dividing by a conditional signed normalizer there. Sequentially
replace the conditional at each member of a fixed S. Its limiting
Gaussian is independent of every frozen variable, so the telescoping
gives the asserted product law even for adjacent sites and arbitrary
bounded joint tests, not only pairwise moments.

**Readouts.** Take pin 0 and its opposite slot 1. In the ordering
1,...,7 the entries of 48 L_red^{-1} are 16 for the pinned partner's
diagonal, 14 for all other diagonals, 8 between slot 1 and any other,
6 for the other opposite pairs, 7 between remaining different axes.
Both matrix products with the actual seven-row Laplacian give 48 I.
The one-component variance of a contrast sqrt(m)(b_a−b_b) is
2/[3(1+γ²)] for opposite half-slots but 7/[12(1+γ²)] for different
axes. Hence sqrt(m) times their actual hyperbolic pair distance
converges weakly to the 3D radial Gaussian (Maxwell) law with
that component variance: the normal-coordinate distance differs
from |b_a−b_b| by higher order on the shrinking patch.

Stock HanConditionalRapidityGaussian 3002df84 checks the actual
inverse, all 56 ordered nontrivial contrast entries, phase transport
in the tangent and the two Hessian normalizations. Finite-m
axial magnetic jets are in the historical Mathlib sources. The
physical conditioning, Haar substitution and total-variation
Laplace estimate above are analytic, not an end-to-end Lean receipt.
