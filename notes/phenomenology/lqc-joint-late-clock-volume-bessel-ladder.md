[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Genuine double scaling: a whole Bessel ladder for late-clock high-volume packets

The [fixed n sideband expansion](lqc-genuine-volume-neighbor-sideband.md) cannot be substituted at j of order T²; its coefficients grow with volume. In a joint limit of the *true original* infinite lattice one can instead determine the entire centered conditional volume distribution. Fix R>1, let the starting optical clock T→∞ and actual volume j→∞, and let j/T²→s∈[0,∞). Take any compatible regular reflection with the prepared e_j mapped to a phase times e_j (e.g. a fixed diagonal reflection), and the normalizable positive-band packets with these strict traces. Then on the scalar interval T≤τ≤RT the distribution of ℓ=N−j converges in total variation to

    π_s(ℓ)=(1−R⁻¹)⁻¹∫_1^R J_ℓ(β s/u²)² du/u²,
    ℓ∈ℤ,                     β=c²/q.

The conclusion is uniform in the packet's sufficiently narrow fixed positive energy resolution, not in its probability of being in the conditioning interval. It also holds if that resolution shrinks with T. For s>0 a nonzero total sideband probability survives: a set of mutually independent oscillator volumes is not a uniformly valid description. No WDW continuum approximation in n is used.

## Uniform wave approximation in the exact sine representation

Write χ=Σ(u_n/n)sin(nb), with ∥u∥²=Σ n |χ̂_s(n)|²; a normalized single volume j has χ=sin(jb)/√j. Odd 2π-periodic sine fields retain both physical Dirichlet endpoints, including the original lowest row. The exact equation at constraint energy E in τ=exp(aφ) is

    χ_ττ−(v∂_b)²χ + m_E τ⁻²χ=0,
    v(τ,b)=sqrt[d²+4κτ⁻² sin²(b/2)],   κ=c²/a²,
    d=√q/a,       β=κ/d²,                m_E=1/4+E/a².

The sine-coordinate identity is [derived from the physical volume rows](lqc-exact-instantaneous-spectrum.md). Define real lifts Q_σ(τ,b) with Q_τ=σv Q_b and Q_σ−b−σdτ→0 for σ=±. Starting at b and running b' =−σv forward to clock L gives Q_σ as the limit of b(L)+σdL; v−d and its spatial derivatives are O(τ⁻²), so the limit exists in C^k modulo the linear b term. The transport maps are periodic circle diffeomorphisms with uniformly bounded Jacobians and inverse Jacobians, and Q_−(τ,b)=−Q_+(τ,−b).

The expansion needed to control the **large j phase** is

    Q_σ = b+σdτ−σdβ/τ + β sin b/τ² + O_C^k(τ⁻³).

Simply integrating a residual O(τ⁻³) would not justify this remainder. Insert the additional trial phase 2σβ cos b/(dτ³) first. Since v/d=1+β(1−cos b)/τ²+O_C^k(τ⁻⁴), the transport residual through τ⁻² vanishes, and the derivative of this additional b term cancels −2β sin b/τ³ from the time derivative. The remaining O_C^k(τ⁻⁴) can be integrated to infinity along the true characteristic with uniformly bounded spatial derivatives, costing O_C^k(τ⁻³).

For each sign σ of the original temporal trace, use

    [exp(ij Q_σ(τ,b))−exp(−ij Q_{−σ}(τ,b))]/(2i√j).

This is odd and has exactly the correct free right-end trace at each fixed j. A chiral summand f with f_τ=±v f_b has f_ττ−(v∂b)²f=±v_τ f_b **exactly**. The composition with Q_σ is bounded uniformly in H^{1/2} by interpolation of its L² and H¹ bounds; normalized chiral data have O(1) H^{1/2} norm regardless of j. Therefore the residual due to v_τ f_b is O(τ⁻³) in H^{−1/2}; multiplication by the smooth v_τ costs O(τ⁻³). The mass residual is O_{E₀}(τ⁻²) there. On the odd subspace H^{−1/2} is precisely the needed K₋₁ forcing norm. The bounded true weak propagator and its zero-trace backward integral control the difference from the actual right solution by O_{E₀}(1/τ) in X₀, uniformly in j and 0≤E≤E₀. This is where avoiding a strict-energy estimate on the residual matters: using K instead of K₋₁ would have left a spurious large j cost.

For 1≤j≤C T², replacing Q_σ by its displayed expansion changes each normalized wave by O(j/T³) in H^{1/2}; use the L² difference O(j/T³) before normalization and the H¹ bound O(j²/T³), then interpolate. Thus on T≤τ≤RT the normalized true sine field is within O(1/T+j/T³) in K of

    exp[iσ j(dτ−dβ/τ)] sin[jb+(β j/τ²)sin b]/√j.

This is also valid for the two-sign standing wave and the actual positive-band packet: its local waveform is the genuine average of fixed-trace waves over E, and the approximation is uniform in E. Common scaling of both signs is immaterial to the conditional counts.

## Sideband law without fitting discrete modes

At z=β j/τ², the exact sine coefficient at volume k≥1 in the last display, relative to the common phase, is √(k/j)[J_{k−j}(z)−J_{−k−j}(z)] in the original normalized volume basis. This follows directly by expanding exp(i z sin b) in its Fourier series. For bounded z the factorial Fourier tails suppress the aliased negative frequencies; the √(k/j) factor changes the centered profile by O(1/j) in ℓ². Parseval controls the whole probability vector in ℓ¹, not just a single channel. Varying z changes its amplitude vector Lipschitz-continuously in ℓ² (differentiate exp(i z sin b)); thus the probability vector is Lipschitz in ℓ¹.

The standing cross term has common rapidly oscillating phase exp[2ij(dτ−dβ/τ)] and derivative of its phase of modulus ≥2jd. Integrating by parts on [T,RT] with the original weight τ⁻² kills it after normalization by O_R(1/(jT)); the ℓ¹ norm of the derivative of the squared Bessel vector in z is uniformly bounded by Cauchy–Schwarz and Parseval. The remaining mean is the displayed positive Bessel mixture after writing τ=Tu. In particular the total variation error is O_{R,C,E₀}(T⁻¹+j⁻¹+|j/T²−s|) for bounded ratios, up to the harmless conventions between total variation and ℓ¹.

The limiting law is symmetric with sum 1. Its variance is β²s² K_R/2 where K_R=(1−R⁻⁵)/(5(1−R⁻¹)): Parseval applied to the b derivative gives Σℓ² J_ℓ(z)²=z²/2. This is the variance of the **limiting law**; total variation alone does not assert convergence of unbounded centered second moments of the actual packets. For small s the two nearest limiting probabilities start as β²s²K_R/4, consistently with the leading large-j part of the fixed-volume theorem. The exact physical first volume boundary is not discarded, but its alias is asymptotically invisible to this particular moving sequence of high-volume measurements.

Lean 4.37.1 `LQCExponentialDoubleScaleVolumeSidebands.lean` checks the full second-order residual of the chiral transports, both signs and the indispensable third-order phase counterterm, the mirrored phase, and the Fourier variance numerator. Characteristics, weak clock estimates, Fourier asymptotics and total-variation convergence are analytic.
