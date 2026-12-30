[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A late proper-time Weyl tide from initially isotropic data in both original clocks: the small-gradient and late-time limits do not commute

The marked worldline starts with the same flat spatial metric, isotropic extrinsic curvature and zero electric Weyl curvature in both matter prescriptions. A weak *outward* gradient at its reflection plane changes the leading late proper-time curvature from Ricci to Weyl, even though local matter energy remains strictly positive at every finite epoch. There is an explicit nonlinear crossover variable and a subleading scalar invariant which tells Brown and Gaussian clocks apart. This concerns the actual plane Einstein/material-clock evolutions and precisely ordered semiclassical readouts from the original HLL graph. It does not posit a new homogeneous cosmology or assert at all times the validity of a single fixed-Planck fixed-volume lattice approximation.

## Exact scattering data of the central equations

Use signature −+++ and the signs of canonical-dust-plane-central-flow.md. At Λ=0 launch q_ij=δ_ij, K_ij=−H(x)δ_ij with H even about x=0, b=H(0)>0, a=H''(0), and α=a/b³. In this result take 0<α<3/4, opposite to the cosine maximum previously checked at D=4. The smooth periodic family H=b+αb³(1−cos kx)/k² with sufficiently large k/b satisfies initially |j|<E; the minimum at x=0 is identified by the same material marking. D=(1+3bτ/2)^(2/3) is the exact transverse ruler in both clocks at the same central proper time τ. A=D y is the longitudinal ruler, and r=R D³/(3b²) denotes the dimensionless spacetime Ricci scalar measured there. With k_B=4α/15, the Brown solution is

    y_B=1+k_B(D−D^(−3/2)),       r_B=1/y_B .

The Gaussian Einstein equations at the same center are the closed system
    (D^(5/2)y')'=D^(3/2)Z,       Z'=α D^(−5/2)y^(−2),
with y(1)=1,y'(1)=Z(1)=0. The normal energy crossing this marked cell gives r_G=M(D)/y(D),
    M(D)=1−(2α/3)∫₁ᴰ z^(−3/2)y(z)^(−2) dz .
Thus M is the central normal-energy numerator g E A D²/(3b²), not a separately postulated homogeneous dust mass. Interchanging the three integrals gives an especially useful **exact** decomposition:

    y(D)=M(D)+(2/5)D Z(D)+(4α/15)D^(−3/2)∫₁ᴰ y(z)^(−2) dz.            (1)

Indeed K(D,z)=(2/5)D z^(−5/2)−(2/3)z^(−3/2)+(4/15)D^(−3/2) is the kernel for y−1 after the factor α is taken out. At z=D all three terms cancel. For u=√(D/z), multiplication by 15 u³ z^(3/2) gives (u−1)²(6u³+12u²+8u+4), positive in the integration interior. Also directly Z'>0, y'>0, so 1≤y≤1+αY₁(D), where

    Y₁=(4/15)(D−D^(−3/2))+(4/3)(D^(−1/2)−1).

These bounds on every finite D continue the real central ODE throughout [1,∞); M(D)>1−4α/3>0. Its region along the central curve is an actual local Einstein evolution. On each finite interval the analytic tube construction of canonical-dust-finite-epoch-ricci.md applies: A=D y>0 and B=D>0 provide the positive lower bounds in the reflection-regular system ∂_τ Z=F+M₀ r∂_r Z. Brown's tilted comoving solution likewise extends a positive-width tube for each finite interval since A_B>0 there. The unique analytic germs match on overlaps and cover arbitrarily late proper time on this marked geodesic. A uniform tube width, absence of caustics elsewhere on the slice and global future completeness of a periodic universe are NOT required or established.

The limiting Gaussian constants are fixed by the original dynamics, without fitting a power law:
    k_G=(2α/5)∫₁^∞ z^(−5/2)y(z)^(−2) dz,     0<k_G<4α/15,
    M_∞=1−(2α/3)∫₁^∞ z^(−3/2)y(z)^(−2) dz,  1−4α/3 < M_∞ <1.
Since y≥1 these integrals exist. Equation (1) gives the uniform estimate y−M_∞−k_G D=O(α D^(−1/2)) using only y≥1: for the three remainders majorize y⁻² by 1, before multiplying by their D factors. Conversely this shows y∼k_G D for each α>0. Now y(z)⁻²=O_α(z⁻²) sharpens all tails in (1), giving the genuine scattering expansion

    y_G(D)=k_G D + M_∞ + c_G D^(−3/2)+O_α(D^(−5/2)),
    c_G=(4α/15)∫₁^∞ y(z)^(−2)dz >0 .                                  (2)

In particular the *intercept of the longitudinal expansion equals the surviving local material mass fraction*, although the latter was obtained from flux conservation, not from extrapolating the metric. Brown has intercept one and opposite-sign decaying coefficient, −k_B. The two transverse rulers still agree exactly. For every D>1 the longitudinal Gaussian ruler is smaller: y_B−y_G≥(4α/3)(1−D^(−1/2))>0. At fixed positive gradient, A_B/(D²)→k_B and A_G/(D²)→k_G<k_B. Both r_B and r_G tend to zero as 1/D, with respective leading constants 1/k_B and M_∞/k_G. Thus actual R decays as D⁻⁴, not as D⁻³.

## The invariant tidal split and the noncommuting physical limits

At the center j=0 and the orthonormal rest stress has zero pressure. R_00=R/2. The transverse tidal components in a normal orthonormal frame equal −D̈/D=b²/(2D³), fixing the radial one by trace as R/2−b²/D³. Plane translations, rotations and transverse reflections force the magnetic Weyl tensor on this worldline to vanish; equivalently all R_{0ijk} terms with unequal diagonal directions vanish by the symmetries and the two normal/radial flux and expansion gradients vanish at the reflection plane. The electric Weyl eigenvalues are (−2e,e,e), e=b²/(2D³)−R/6. Hence

    C_abcd C^abcd = 48e² = (4/3)(3b²/D³−R)²,
    K=R_abcd R^abcd = C_abcd C^abcd+5R²/3 .

Signs here refer to −D̈/D in the geodesic-deviation convention. The initial e is exactly zero even with α>0; at late times the leading radial/transverse tidal eigenvalues are (−4,2,2)/(9τ²), while R=O(τ^(−8/3)). In particular for both clocks and each 0<α<3/4,

    lim_(τ→∞) τ⁴ C_abcd C^abcd=64/27 .

At exactly α=0 the central worldline is FLRW and C_abcd C^abcd is zero at every τ. Thus the limits α↓0 and τ→∞ of this dimensionless observable do not commute. This is relative Weyl dominance in a regular dilute local future, not a divergent scalar or instability of the original field equations at finite time.

## Resolve the delayed epoch instead of extrapolating a finite-time Taylor coefficient

Let s=αD stay strictly positive and finite while α↓0. Then τ is of order α^(−3/2)/b, a genuine late proper time. Pointwise at fixed z, (y−1)/α→Y₁(z); moreover 0≤(1−y⁻²)/α≤2Y₁(z). The latter function is integrable against z^(−5/2) because Y₁(z)=O(z). Exact evaluation gives ∫₁^∞ z^(−5/2)Y₁(z)dz=2/9. Dominated convergence therefore yields

    k_G=(4/15)α−(8/45)α²+o(α²),
    M_∞=1−(4/3)α+o(α).

For the second statement y⁻²≤1 suffices inside the integrable z^(−3/2) kernel. The error estimates before (2), UNIFORM in α, now apply with D=s/α; the y and M tails cost only O_s(α^(3/2)). Set A_s=1+4s/15. Then
    y_B=A_s+o(α),
    y_G=A_s−(4/3+8s/45)α+o(α),
    r_B,r_G→1/A_s,        (r_B−r_G)/α → [8s/45]/A_s² .                 (3)

The two clocks agree on the leading crossover, but the first difference is nonzero, signed and invariant. The normalized curvature C²D⁶/(12b⁴)→[4s/(15+4s)]². For example s=1/4 gives r→15/16, C²D⁶/(12b⁴)→1/256 and (r_B−r_G)/α→5/128. This is not the old fixed-D quadratic curvature coefficient evaluated at D diverging beyond its controlled perturbation radius.

## How the original graph measurements reach (3)

At each fixed D, use the genuine local positive HLL h_c and AL volume readings, in a regular bounded detector window around the homogeneous orbit. Their calibrated ratio gives the Ricci reading as in canonical-dust-finite-epoch-ricci.md; no commuting H–volume measurement is imposed. The conserved label and D fix the area/time scale, and the tidal invariant here is inferred using its *proved* central Einstein identity. At each fixed variation order p, fixed D and finite list of Fourier harmonics the two actual graph response coefficients around homogeneous data converge by (effective semiclassical limit first, then extraction of the p-th preparation variation, then graph mesh limit). The original nested Euclidean/Lorentz canonical dynamics, not an invented three-variable graph Hamiltonian, enters these measurements.

There is a single convergence disk in the *scaled* parameter s for this comparison, uniform in the late observation time. On the complex ball ||y−1||∞≤1/4 over [1,D], the Volterra norm is Y₁(D)≤4D/15. For |α|≤1/(2D) the displacement is at most (1/2)(4/15)(16/9)<1/4, the contraction at most (1/2)(4/15)(128/27)<1, and |y_B|≥1−2/15. The absolute bounds for r_B and r_G are therefore uniform in D on |s|≤1/2. For every fixed real 0<s<1/2, the Taylor tail after order p of the normalized scalar difference is ≤C(2s)^(p+1)/(1−2s), independent of D. To resolve the subleading split in (3), choose p(D) so D(2s)^p(D)→0 (a fixed sufficiently large multiple of log D suffices). Perform the finite p(D) physical graph response limits at each D **before** increasing D. This recovers both the leading crossover and the invariant scaled difference from genuine graph proper-time experiments. Equivalently a sufficiently accurate finite sequence can be chosen on any prescribed discrete list of epochs. It is not a proof of unrestricted unfiltered Brown mesh stability for fixed gradient, or of a uniform simultaneous whole-graph quantum error estimate at fixed ħ, mass and volume. The separate compact fixed-ħ range theorem does not rely on this ordering.

Lean checks the sign and factorization of the full Volterra kernel, exact convergent first moment, geometric trace/Weyl identities, uniformly scaled analytic bounds and numerical crossover benchmark without new axioms. The Einstein PDE tube, scattering proof, asymptotic limits and extraction from the original graph are analytic.
