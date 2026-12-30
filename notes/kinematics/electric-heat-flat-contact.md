[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Two electric handle fluxes: nonhitting flat locus with a measurable positive flat contact source

## The actual orbit and elliptic operator

Take two independent based geometric cycles U,V on an analytic AL graph, each with a unique private chord. Overlapping tree routes are allowed. Existing manifold-wilson-measured-handle.md proves conditional independence of U,V, including all spectator edges. Write x=tr U/2, y=tr V/2, z=tr(UV)/2 and D=1−x²−y²−z²+2xyz. Then D=|Im U × Im V|²=(2−tr[U,V])/4. The Gauss orbit is the compact Fricke solid D≥0, |x|,|y|≤1; product Haar on it is (2/π²)dx dy dz. This rescaling of earlier raw trace formulas is important. Both electric instruments are true private-edge Casimirs, e.g. factors from their own transverse flux squares; positive stiffnesses a,b are retained separately. Their heat generator is L=aΔ_U+bΔ_V (negative semidefinite), generators iσ_i/2. This is electric kinetic propagation on a fixed geometric sector, not the physical Hamiltonian of quantum gravity.

For f(x,y,z), Lf=div(G∇f) with independent entries
4G_xx=a(1−x²),  4G_yy=b(1−y²),  G_xy=0,
4G_xz=a(y−xz),  4G_yz=b(x−yz),  4G_zz=(a+b)(1−z²).
Indeed on each private chord rotate to the left/right frames in which the first product derivative gives Im(UV) in the appropriate local coordinates. Dot products Im U·Im(UV)=y−xz and Im V·Im(UV)=x−yz follow from quaternion multiplication. Equivalently the two individual generators give Lx=−3ax/4, Ly=−3by/4, Lz=−3(a+b)z/4; these are exactly the row divergences above. At a=b=1, 64 det G=D(2−x²−y²). Generic configurations have three independent gauge-invariant tangent directions, not just the two single-loop class angles.

For equal heat times s and the complete single-frame two-loop heat-copy channel: put A_s=e^(−3s/4), B_s=e^(−2s). Means of the fine half-traces (x',y',z') are (A_s x,A_s y,A_s² z). Var(x')=(1−B_s)/4+(B_s−A_s²)x², similarly for y'; Var(z')=(1−B_s²)/4+(B_s²−A_s⁴)z². Cov(x',y')=0 but
Cov(x',z')=A_s[(1−B_s)y/4+(B_s−A_s²)xz], and likewise exchange x,y.
To derive this use the spin-1 part of the S³ heat second moment: for q a unit quaternion, the conditional real 4×4 second moment is (1−B_s)I/4+B_s qqᵀ, by decomposition into constant and degree-two traceless spherical harmonics. The product under independent central increments has the single-group heat law at time 2s about UV. These are joint physical measurement errors on a real graph, giving Cov/(2s)→G for a=b=1. Independently conjugacy-averaging the two local loops instead loses the dot product: E z'=A_s²xy rather than A_s²z.

## Actual return/hitting test for zero commutator curvature

Set W=(ax/2,by/2,(a+b)z/2). The exact identity G∇D=−D W implies L(log D)=−(a+b) throughout the noncommuting interior, since div W=a+b. Since 0≤D≤1, apply Itô's identity to −log D stopped when D first reaches ε (from D>ε):
Pr{τ_ε≤t} ≤ [−log D(initial)+(a+b)t]/log(1/ε).
Thus two initially noncommuting Brownian holonomies almost surely never commute exactly over any finite time. Starting on a commuting pair, unrestricted product heat has a smooth density at every t>0; applying nonhitting at all positive rational start times proves it leaves the commuting locus immediately and never returns. This is not a claim that small curvature has negligible density or that imposing exact flatness yields no states.

## Singular source, with its entire Wilson spectrum

The same function has a nonzero singular source as a DISTRIBUTION. For smooth invariant tests on the actual compact pair, write their orbit tests initially as invariant polynomials (or smooth functions extending across the Fricke solid). Integration by parts gives
    L log D = −(a+b) µ_AL + (a+b) ν_ab ,
where ν_ab is a positive *probability on the commuting locus*, not a reflection law for Brownian path hits. To justify integration by parts remove D<ε. The first boundary term log ε ∫ G∇f·n dS tends to zero since G∇D=−DW. Equivalently it equals ε log ε times a coarea integral of a bounded function. The pushforward density of D obtained in manifold-wilson-measured-handle.md is bounded at zero. The remaining boundary flux is the ordinary outward flux of W on the two graphs z=xy±√(1−x²)√(1−y²); these charts have integrable slopes, and the edges have no residual mass as their angle strips shrink. Algebraically one can avoid limiting a normal current: use L(log(D+ε))=−(a+b)D/(D+ε)+ positive concentration term after the first divergence, or the Lipschitz cutoff log(max(D,ε)) and weak convergence of G∇log(max(D,ε)) to −W. Log D is integrable (bounded gap density). The weak divergence therefore produces exactly the classical flux of W at the boundary. Product Peter–Weyl invariant polynomials approximate smooth invariant tests in all derivatives, justifying the identification on the ambient SU(2)² as well.

Put x=cosθ,y=cosφ with 0<θ,φ<π. On EACH of the two sheets z=cosθcosφ±sinθsinφ, the *unnormalized* contact density relative to dθdφ is
    [a sin²φ + b sin²θ]/π² .
Proof: the divergence theorem contributes (2/π²)|W_z−W_x∂xz−W_y∂yz| dxdy, and the square roots in dxdy cancel the chart slopes. Each sheet has mass (a+b)/2. In signed torus angles, modulo simultaneous Weyl reversal, the normalized density relative to flat Haar is
    dν_ab / dµ_flat = 1 − [b cos(2θ)+a cos(2φ)]/(a+b).
In particular ν_ab differs from actual scalar torus BF heat rigging at the identity commutator, which is uniform on this same pillowcase ([Sengupta](https://arxiv.org/abs/hep-th/9402140), and heat-rigged-torus-and-normal-charge.md).

The adjoint characters of the two true handles integrate to a/(a+b) and b/(a+b), respectively; that of their product integrates to 1. For equal costs, the fundamental-halftrace square of either loop has three distinct averages: ordinary AL 1/4, electric contact 3/8, BF flat rigging 1/2. Thus the edge-stiffness ratio is recoverable by a simple gauge-invariant spin-one measurement *within the same flat support*. A handle slide (U,V)↦(UV,V) distinguishes the electric contact law from a topological measure. More generally ∫cos(mθ+nφ) dν_ab vanishes except at (0,0) and (±2,0),(0,±2), where it is 1 and −b/[2(a+b)], −a/[2(a+b)] respectively. This exhausts all even-under-simultaneous-reversal Fourier probes, including products of flat Wilson words.

Do not equate the stopped log drift with an unconditional expectation identity without the contact term: e.g. at Haar stationarity the mean log D is constant, not linearly decreasing. The pathwise nonhitting statement and the nonzero distributional source do not contradict each other.

**Validation.** ALTwoLoopFluxHeat (a8b75b920823e7b958a66c5f6d4d677a7ba7f4a0cd36057c65e95fcd482ecaac) and ALCommutingFluxContact (36d08ef91c8545d32825d9d01080b5c6a0d1ec4f13586a3b0bfddb12deb87897) are bounded stock Lean receipts. They cover actual unit spin-quaternion commutator, row contractions, determinant, log-current cancellation, anisotropic outward sheet Jacobian, torus harmonic weight and the adjoint readout identities. The ambient heat, stopping argument, distributional identification, and operator interpretation are the analytic layer above, not Mathlib-verified probability theory.
