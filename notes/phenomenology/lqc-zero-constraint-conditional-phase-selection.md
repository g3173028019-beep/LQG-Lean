[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# When does the zero-constraint measurement actually select a reflection phase?

The [phase-ensemble bare rigging](lqc-all-channel-phase-averaged-bare-rigging.md) should not be confused with a physical principle selecting one self-adjoint original domain. Retaining the **classical reflection-phase label** of that actual ensemble supplies an exact diagnostic for such selection, with positive probabilities. On the genuine coupled constraint this determines the conditional phase law in terms of the remaining Weyl Schur contraction. In a single rotated channel it gives a complete criterion for whether the ordinary zero measurement selects a phase, and if its phase law converges it also determines the unprocessed, **fixed-phase** two-source zero response for all nonselected phases. It leaves the existence/value of the true unaveraged Weyl limit as a separate analytic question.

Use the finite strict flux subspace J, matrices M(z), G_z and real probe maps K₀,H₀ of the previous all-channel construction. Set z=iε, κ=4a (or κ=4ad for the unscaled first raw volume probe). The real phase parameter t has Cauchy law α_κ. Parametrize its circle by ζ=(t−iκ)/(t+iκ), so α is precisely uniform angular probability. The actual reflection on the rotated subspace is −ζ (on its complement still −I). Put

    Q=(M+iκI)⁻¹,          C_ε=(M−iκI)Q.

By Im M=ε G_z*G_z>0 in finite J, C_ε is a strict contraction. Indeed ||(M−iκ)x||²≤||(M+iκ)x||², the squared difference being 4κ Im<x,Mx>. We keep the true unknown M; no particular off-shell boundary density model is inserted.

For each ε>0 and each genuine source pair k_x,h_x (the flux x is one input), measure zero constraint with the positive Poisson energy filter ε/[π(E²+ε²)] after sampling the uniform real domain phase. This defines a finite positive phase measure ω_{J,ε} in the input channel space; both probe probabilities are added, never their amplitudes:

    <x,ω_{J,ε}(dζ)x>
       = [<k_x,K_ε(A_t)k_x>+<h_x,K_ε(A_t)h_x>] dα(t).

The same statement holds for cross-pairs by polarization, hence genuinely retains incoming channel coherence. It is a conditioning on an external boundary ensemble chosen for this experiment, not a phase operator of one fixed domain.

## Exact angular moments of the residual Weyl problem

Before taking the imaginary part of the resolvent, the leading nonconstant summed response on J is

    S_t=M+(M²+κ²I)(tI−M)⁻¹
        = iκ(ζ I+C_ε)(ζ I−C_ε)⁻¹.

This equality is the literal Cayley substitution t=iκ(1+ζ)/(1−ζ), M=iκ(I+C)(I−C)⁻¹, with the only commutation used being between M and its own rational functions. Thus its imaginary part is κ times the positive matrix-valued Poisson kernel Re[(I+conj(ζ) C)(I−conj(ζ) C)⁻¹]. Its normalized angular zeroth moment is I, and its n-th moment weighted by ζ^n is C^n for integer n≥1, by the convergent matrix geometric series; negative moments are (C*)^n with the conjugate exponent. This is positive for every finite constraint resolution, no assertion that C must have a limit.

The actual numerator errors do not invalidate these moments even when a near-real M makes a sharply localized resonance in phase. For all fixed integers n the original true rank-one/matrix resolvent correction satisfies the exact contour or Fourier formula

    B_n = ∫ ζ^n(tI−M)⁻¹ dα(t) =
         −Q                                  (n=0),
         Q(C^{n−1}−C^n)=2iκ Q² C^{n−1}     (n≥1),
         0                                   (n<0).

Indeed (tI−M)⁻¹=(1−ζ)Q(ζ I−C)⁻¹, and expand the latter inverse in negative powers of ζ. Apply this integral to the true source corrections (−M+E), (κI+L) with E=z G_conj(z)*V and L=z G_conj(z)*W. The uniform fixed-probe error estimates of the previous theorem still hold: for n=0 they were already given; for n≥1 the extra Q and C factors have bounded norms, commute with M and Q, and the mixed large-M error is bounded by G_z Q M Q C^{n−1}=(G_z Q)(I−iκ Q)C^{n−1}. The two-defect expression G_z Q² C^{n−1} G_conj(z)* is bounded by O(1/ε) using the two separate defect-leg estimates ||G_z Q||, ||Q G_conj(z)*||≤1/(2√(κε)). Taking operator imaginary parts uses both positive and negative Fourier moments, and reality again gives the transpose in source probes. All reference scalar terms have vanishing imaginary contribution in the limit. Therefore the actual measured moments obey, on every fixed strict pair and uniformly in the number of other simultaneously rotated channels,

    ∫ ζ^n dω_{J,ε}(ζ) = (κ/π) C_ε^n + o_fixed(1),   n≥0,

with adjoint moments at negative n. In particular any continuous phase readout, approximated uniformly by trigonometric polynomials, has the same limiting statistics as the contraction's operator Poisson kernel whenever those moments converge. At n=0 this recovers the exact uncalibrated all-channel norm. A phase/energy POVM weak limit can also be taken in the full auxiliary H by retaining this compact phase coordinate along the earlier tight-energy subsequences; the uniform moment estimates continue to apply on fixed input probes. Its existence does not put a unique phase law at E=0 unless the stated moment limits exist.

## Single rotated channel: criterion for physical phase selection and the fixed-domain raw limits

In one genuine channel C_ε is a scalar in the open disk and total success tends to κ/π. The normalized phase distribution of the actual measured near-zero pairs is therefore weakly asymptotic to the ordinary scalar Poisson distribution centered at C_ε, even if C_ε varies with ε. To see this without a uniform pointwise denominator bound, the moment identities above and positivity give convergence of integrals against every fixed continuous phase test by uniform polynomial approximation. No total variation rate near a degenerating resonance is assumed.

There is a unique weak conditional phase limit if and only if C_ε tends to some C₀ in the closed disk. Necessity follows already from its actual first moment; sufficiency from the moments of all trigonometric polynomials. If |C₀|<1 the limiting phase law is the smooth positive Poisson kernel (1−|C₀|²)/|ζ−C₀|², with positive weight on every arc. If |C₀|=1 it is the point probability at ζ=C₀, selecting the real-domain reflection −C₀ in this conditional experiment. If C_ε has no limit, there is no regulator-stable selected phase on this test algebra. These criteria require no statement that the unmodified local scalar action alone specifies the phase.

One can also read off the *unaveraged* zero threshold of the same two fixed real compact-clock probes once this scalar Weyl endpoint is known. Write m(iε) for M and suppose first that C₀ lies inside the disk. Then m→x+iy with y>0, and for every fixed finite t the exact rank-one resolvent formula gives ordinary Abel group-average densities

    d_k(t) = t² y/[π((t−x)²+y²)],
    d_h(t) = κ² y/[π((t−x)²+y²)].

The reference t=∞ has d_k=y/π and d_h=0. The expressions follow by comparing t m/(t−m) and κ²/(t−m) in the two real quadrature channels; numerator errors tend to zero since the denominator stays away from zero. The previously proved folded Stieltjes argument transfers any such finite positive Abel limit to the ordinary symmetric sharp and Gaussian regulators, for each individually. These are actual raw compact-source spectral densities, conditional on the existence of the genuine scalar Weyl limit, not obtained by recalibrating the probes.

If the conditional phase concentrates on the boundary at a real parameter t₀, then m→t₀ with Im m→0. For every fixed other t the two positive Abel responses tend to zero; by positivity so do their sharp/Gaussian normalized limits. The same is true at reference t=∞ because Im m→0 and h is a reference range vector. If it concentrates at ζ=1, equivalently t₀=∞ and |m|→∞, every finite t has zero raw limits: t m/(t−m) tends to the real number −t and κ²/(t−m)→0. Possible nonzero, infinite or nonconvergent response at the uniquely selected phase itself is not determined by this identity. Conversely absence of a unique C_ε limit implies failure of a unique phase law but need not cause every fixed phase's raw response to fail. These are exact mathematical criteria for physical selection within the stated ensemble; the original fixed-domain Weyl limit still requires solving the original scalar-past problem.

For many channels any strong contraction limit C₀ yields the operator Poisson moments C₀^n. If C₀ is unitary, the limiting channel-to-phase POVM is precisely its spectral PVM (all bounded circle tests by polynomial density); independent eigen-directions then select corresponding phases. For a general contraction only a positive phase POVM, not a sharp universal phase, follows. No all-channel endpoint convergence is presumed.

Lean 4.37.1 LQCExponentialPhysicalPhaseConditionalLaw.lean certifies the exact physical Cayley contraction numerator, angular matrix cross-multiplications, Fourier difference and two-probe imaginary numerator. Actual resolvent averaging, moment convergence and phase selection are analytic.
