[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Do the genuine quantum Killing-cycle lengths reconstruct the areal clock in polarized Gowdy?

**Positive result in an exactly reduced vacuum GR sector.** A fixed-time polarized Gowdy metric does not give two pointwise reciprocal normal-ordered length operators. It does give two nontrivial, oppositely charged random length measures, and in their common finite-second-moment range the *already continuous* measures recover the geometric torus-orbit area by a neutral point-split measurement. This is not a small-amplitude truncation around Minkowski space.

## Actual metric and residual physical constraint

Use the areal/conformal angle gauge on T³, x,y,z of period 2π, fix positive homogeneous normalization κ, fix the identical homogeneous anisotropy mode to zero (an added classical constant only rescales the two lengths oppositely), and mark the y,z homology generators. For polarized vacuum Gowdy the Killing block is t(e^P dy²+e^(−P)dz²), t>0, Ptt+Pt/t−Pxx=0. Consequently the two physical cycle lengths are classically 2π√t e^(±P/2); the orbit area is exactly A₀=(2π)²t. This uses the full nonlinear exponential metric, not three independent scalar fields. For the metric, area clock and translation constraint see [Berger–Moncrief, Sec. III](https://arxiv.org/abs/gr-qc/9307032). Use the unitarily evolved Fock quantization with the rescaled field, [Corichi–Cortez–Mena Marugán](https://arxiv.org/abs/gr-qc/0603006).

State explicitly the convention for the coupling: S_rad=(κ/2)∫t(Pt²−Px²)dt dx. Then ξ=√(κt)P has canonical kinetic normalization and ξ_n''+(n²+1/(4t²))ξ_n=0. We use a translation-invariant Gaussian Fock vacuum, either the preferred massless reference at the observed slice or that reference evolved from another fixed positive time. The latter is still spatially diagonal. At high n the Fourier field variance relative to the massless reference is 1+O_t,t₀(n⁻¹): Duhamel for the oscillator on the compact positive time interval, with bounded time potential, bounds the mode-function correction by O(n⁻¹) times its n^(-1/2) reference size. With the orthonormal modes exp(inx)/√(2π), the real configuration field X=P/2 has covariance at fixed t

    K(r) = b log(1/|2 sin(r/2)|) + R(r),        b=ℏ/(8πκt).

Indeed the canonical massless ξ covariance is [ℏ/(2π)]Σ_{n≥1}cos(nr)/n. R is a continuous translation-invariant remainder with absolutely summable Fourier coefficients; R=0 in the instantaneous massless reference. Thresholds below are in this stated reduced normalization, not universal cosmological time scales. The remaining global momentum constraint acts by rigid x translations. Therefore averages over dμ(x)=dx/(2π) of the cycle observables are genuine translation-invariant Dirac observables in this deparametrized sector at areal time t. Weighting by dμ uses the residual areal/conformal angle, *not* proper arclength along the third direction. Unmarked, point-indexed observables alone need not preserve the physical subspace.

## What normal ordering does to the lengths

Let X_N contain the independent real sin/cos oscillator pairs 1≤n≤N, v_N=Var X_N(x)=b log N+O(1), and define the dimensionless length measures

    M_N^±(dx)=exp(±X_N(x)−v_N/2) dμ(x).

The actual marked-cycle length measures include the factor 2π√t. Each is a positive martingale against any nonnegative test function. For b<1 its total mass is uniformly L²: the exact two-point weight exp(K_N(x-y)) is bounded by C|2sin((x-y)/2)|^(−b), and K_N→K off the diagonal. Fourier cutoff errors obey K_N(r)=b log(min(N,1/|r|))+O(1) near the origin, uniformly, by Abel summation or splitting at n∼1/|r|. Hence M_N converges weakly almost surely on a countable dense set and in L² for each smooth test. The positive total mass defines a self-adjoint multiplication observable; its translation-invariant average preserves the physical subspace, and the vacuum is in its operator domain.

For the wider 0<b<2 regime the standard one-dimensional subcritical log-correlated Gaussian multiplicative-chaos theorem gives nontrivial mean-preserving measures [Berestycki](https://arxiv.org/abs/1506.09113), [Shamov](https://arxiv.org/abs/1407.4418). The independent Fourier-shell approximants also are the conditional expectations of that chaos against the first N oscillators: the excluded independent Gaussian has expected normalized exponential one. For 1≤b<2 one must *not* say the vacuum is in the domain of the total length operator. Its expectation as a positive quadratic form is finite, but its second moment is infinite: the cutoff second moment diverges like log N at b=1, and up to fixed positive factors N^(b-1) at b>1. Uniform integrability in the known subcritical phase makes each cutoff the conditional expectation of the limit, and Jensen consequently rules out a finite limiting second moment. No claim about a finite-time spacetime singularity, other full-LQG sectors, or critical/supercritical area reconstruction follows from this operator-domain boundary.

Multiplying the *cutoff* normalized lengths at exactly the same x just gives A₀ exp(−v_N), not A₀. Conversely multiplying total masses integrates two unrelated x's, so it is not the area of a single orbit. Neither apparent failure destroys the areal geometry.

## Recover the actual orbit area from two continuum measures without reintroducing a field cutoff

Assume 0<b<1. First take N→∞, obtaining M⁺ and M⁻. Choose a smooth one-sided annular kernel ρδ(h) supported on δ≤h≤2δ, bounded by C/δ and normalized against dμ(h). For any bounded continuous f set

    Aδ(f)=A₀ ∫ f(x) ρδ(y−x) exp(K(y−x)) M⁺(dx) M⁻(dy).

Then Aδ(f)→A₀ ∫ f dμ in the physical vacuum L² norm. In particular the translation-invariant Aδ(1) tends to the *nonrandom* orbit area, although both length measures are fluctuating. At each δ the separated prescription is a positive multiplication operator for f≥0. Since the uniform limit here is only in law-of-configurations L², not an operator-norm claim, a convenient state-independent formulation is that the resolvents of Aδ(1) converge strongly to those of A₀I, also on the physical subspace. This follows from convergence in probability of the multipliers and boundedness of their resolvents; approximate arbitrary vectors by bounded multiplication vectors. The factor exp(K(h)) is the actual vacuum two-point counterterm of opposite charges: at fixed separation the exact first moment is A₀∫f dμ.

**Why the second moment converges.** Write h=y−x, k=y'−x' and r=x−x'. The two-dipole normalized Gaussian fourth moment is

    exp(K(r)+K(r+h−k)−K(r−k)−K(r+h)).

This follows from the actual oscillator characteristic function: after compensating the two self-pair covariances, only their crossed Gram product remains. At each fixed δ one can remove Fourier cutoffs in the four-point expectation, not just in the separate lengths: the kernel avoids opposite charges within each dipole, the two possible like-charge collisions have factors C|r|^(−b)|r+h−k|^(−b), and the two remaining opposite-charge factors are bounded above. This majorant is integrable in (r,h,k) for b<1. The same estimate works for mixed cutoffs because the crossed covariance uses the smaller cutoff of the two Fourier families.

For |r|≤8δ the continuum moment just displayed is bounded by C δ^(2b)/(|r|^b |r+h−k|^b), using chord distances and the bounded R. Integrating with dr ρδ(h)dh ρδ(k)dk gives O_b(δ): scale all three variables by δ and use integrability in r and in k at their separate power singularities. For |r|>8δ all chord ratios are bounded and the exponent tends to zero for each r≠0 by continuity; bounded convergence gives the independent-pair value. Thus the second moment tends to the square of the first. With R=0 one has the sharper upper bound Var[Aδ(1)]=O_b(δ) because the exact sine cross ratio differs from 1 by O(δ²/|r|²) away from the near zone. This is the circle Plücker identity for four half-angle vectors, not an assumption that the two length measures are independent.

Averaging the pair separation is useful. Forcing h=k=δ exactly instead would superpose the two like-charge coincidences: its four-point integrand near r=0 behaves as |r|^(−2b). At fixed δ the direct single-separation L² proof would fail already at b≥1/2. Our annular prescription proves reunion throughout b<1. Whether one can recover an analogous probability or form limit throughout the remaining subcritical L¹ band is not claimed here.

**Native/formal boundary.** ALGowdyNeutralOrbitArea works with arbitrary finite lists of physical sin/cos covariance quadratures: it checks the compensated pair and four-point Gaussian exponents, simultaneous angle covariance, the exact chord cross-ratio cancellation and unit-vector chord identity. The continuum oscillator asymptotic, multiplicative-chaos construction, collision estimates and physical Hilbert-space conclusion above are analytic, anchored to the indicated reduced Fock representation. This is not a full quantization of the unpolarized Gowdy spacetime metric.
