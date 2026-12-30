[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# True transverse area, bounded Wilson and a flux–holonomy phase on one circle

Framework and comparator: [Bahr–Thiemann, Gauss-invariant SU(2) coherent states](https://arxiv.org/abs/0709.4636) study the gauge-orbit peaks, including singular labels; [Thiemann–Winkler](https://arxiv.org/abs/hep-th/0005237) give the underlying edge coherent-state results. We compute the actual magnetic observables below on a single gauge-invariant AL circle, with ordinary Haar, and make no claim to be the first to find semiclassical coherent peaks.

Write w=Tr Z=2cosh(r+iθ), r≥0, and n=d+1=2j+1. At a nonzero effective Hall time s (length plus genuine corner terms), the normalized Riesz vector in the real character basis has amplitudes proportional to exp[-s(n²−1)/4] conjugate(χ_(n−1)(w)). Choose one private disk meeting a circle side transversely once. In area units A_* this actual AL operator has A/A_*=√(j(j+1)). Thus 1+4 A²/A_*² has positive square root n. Holonomy multiplication by W=Tr U is U_+ + U_+*, the unilateral shift d→d+1 plus its adjoint. Let N=d, X=W/2 and J=[N,W]/(2i). J is an honest bounded self-adjoint **area–holonomy commutator** on this one-circle subspace, not a freely assigned angle or a raw SL(2,C) coordinate. From the birth/death rule
  [N,X]=iJ, [N,J]=−iX, [X,J]=P_vac/(2i), X²+J²=I−P_vac/2.
The only failure of a commuting unit-circle pair is a true spin-zero contact.

**Fixed non-real boost.** If r>0, the normalized distribution of n is proportional to exp[−s n²/2](cosh(2nr)−cos(2nθ)). Completing the square and bounding the exponentially small counter-propagating branch gives √s(n−2r/s) ⇒ N(0,1). In particular the scaled actual area s A/A_* tends to r with standard deviation asymptotic to √s/2. For every fixed k≥1, the two normalized amplitudes at indices n,n+k yield
  ⟨U_+^k⟩=exp(ikθ−sk²/8)+O(exp(−c/s))
at fixed r,θ, by the lattice Gaussian sum (Poisson summation, including the missing n≤0 tail). Thus X→cosθ and J→sinθ in mean square. Two labels having the same area and same real Wilson limit but opposite sinθ are distinguished by a true flux–holonomy operator. The physical trace approaches 2cosθ, not Re w=2cosh r cosθ. No eigenvalue phase is taken from a gauge-dependent matrix entry.

More sharply, put B=X cosθ+J sinθ and T=−X sinθ+J cosθ. The preceding k=1,2 and the vacuum contact give Var(B)=(1−e^(−s/4))²/2+exponentially small, whereas Var(T)=(1−e^(−s/2))/2+exponentially small. For P=s(N+1)/2 both Var(P) and Var(T) are s/4+o(s), with [P,T]=−i s B/2. Their uncertainty product attains the leading commutator lower bound. Replacing P by the true s√(j(j+1)) changes it by O(s²) in mean-square norm at fixed r>0 (the small-spin tail is exponentially small).

**Real Gauss labels and the orbit singularity.** For r=0 and 0<θ<π the weights instead reduce to exp(−s n²/2)sin²(nθ). Bounded partial sums of exp(2inθ) and a Riemann sum imply √s n ⇒ |N(0,1)|. The two angular phases have equal weight: ⟨U_+^k⟩→cos(kθ). X is sharp at cosθ, J has limiting mean zero and variance sin²θ. The scaled momentum itself tends to zero; the residual ambiguity is in the bounded, normalized phase diagnostic, not a nonzero classical flux. In particular the globally optimal real trace w=0 retains exactly integer spins. At central w=±2 the character magnitude is n: √s n instead tends to χ₃ with Maxwell density proportional to y² exp(−y²/2), and X→±1,J→0. Accordingly s⟨A²/A_*²⟩ tends to 1/4 at ordinary real labels, 3/4 at the central ones.

**Transition visible to an actual area measurement.** For w_s=2cosh(√s(ρ+iτ)) near +2 (multiply by −1 for −2), n√s has limiting density on y≥0 proportional to
  exp(−y²/2)[cosh(2ρ y)−cos(2τy)].
At ρ=τ=0 take its normalized continuous limit y²exp(−y²/2). Divide by the exact integral √(π/2)[exp(2ρ²)−exp(−2τ²)]. The observable 4s⟨A²/A_*²⟩ tends to
  [(1+4ρ²)exp(2ρ²)−(1−4τ²)exp(−2τ²)]/[exp(2ρ²)−exp(−2τ²)]
or 3 at the common zero. Derivation: the above exact finite-s character weights are Riemann sums after scaling, with Gaussian domination also for second moments; the two stated integrals follow from the Fourier and bilateral Laplace transforms of a Gaussian. Thus there is no uniform one-mode approximation near a central real gauge label. The result uses the eigenvalues of a complex conjugacy class: a non-semisimple Jordan element of trace ±2 is indistinguishable by these one-circle Gauss tests from the corresponding central element; we do not replace r by a matrix singular value.

**Verification.** Stock Lean ALWilsonAreaPhaseCurrent, SHA-256 5c3ad5da1254218740c6466859cb4d9751298b30e863de58c3839af20031525e, proves the all-spin trace/area commutators, rank-one contact, circle-radius relation and Gaussian overlap square completion. SU(2) character fusion itself is in ALComplexWilsonHallReadout. Stochastic limits, Poisson estimates and area distributions are the analytic arguments above, not kernel-verified continuum claims.

