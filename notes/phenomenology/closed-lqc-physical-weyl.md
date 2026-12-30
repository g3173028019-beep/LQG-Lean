[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original APSV k=1 LQC: rigorous two-term physical-frequency Weyl law

CP13 independent original LQC branch. Primary operator: Ashtekar–Pawłowski–Singh–Vandersloot, [arXiv:gr-qc/0612104v2](https://arxiv.org/pdf/gr-qc/0612104), Eqs. (2.20)–(2.33), (3.2), (4.4)–(4.6) and their numerical result (5.3). The older independent rigorous discreteness/finite-rank bound is Szulc–Kamiński–Lewandowski [arXiv:gr-qc/0612101](https://arxiv.org/pdf/gr-qc/0612101). We do not change the operator, scalar clock or area gap. The new statement is the exact two-term integrated physical-frequency counting formula for the original coefficients, including exceptional/generic orientation multiplicities. Companion Lean checks finite normalizations and quadratic form identities; operator theory and integrals are analytic.

## 1. Genuine weighted operator and tails

Use APSV notation: shift v→v+4, K=2 sqrt(2)/(3 sqrt(3 sqrt(3))), ell0³=16 pi², G>0, gamma>0. The physical-frequency generator is H=sqrt(Theta), after the standard diagonal unitary phase in their Eq. (2.24). The positive-frequency Hilbert norm on one lattice is sum_v B(v)|psi(v)|², with

    B(v)=(3/2)^3 K |v| ||v+1|^{1/3}-|v-1|^{1/3}|³,
    C(v)=C⁺(v)=3 pi K G/8 |v+2| ||v+1|-|v+3||,
    C⁻(v)=C(v-4).

For |v| large, B(v)=K/|v| [1+5/(9v²)+O(v^-4)] (binomial expansion); for v≫1, C(v)=3 pi K G(v+2)/4 exactly. The equation is the original flat weighted difference plus the positive diagonal U=Theta-Theta_0. From (2.31), for v>1,

    U(v)=(pi G)/B(v) [
      3K v (t(v)²-sin² t(v))
        +(ell0² gamma²/3)(v/K)^{1/3}],
    t(v)=bar_mu(v) ell0/2, bar_mu(v) proportional to v^-1/3.

Thus U(v)=c v^{4/3}+O(v^{2/3}), c=pi G ell0² gamma²/(3 K^{4/3})>0; the t²−sin²t term contributes only the lower O(v^{2/3}) order. This agrees with Eq. (3.2), but we retain the full actual finite difference kinetic operator, not the WDW approximation.

On a tail v=4n+delta with n large, map u_n=sqrt(B(v)) psi(v) to counting-measure ell². With a_n=C(v)/sqrt(B(v)B(v+4)) the true form is

    q[u]=sum_n a_n |u_{n+1}-u_n|² + sum_n W_n |u_n|²,
    W_n=U(v)+(C(v)+C(v-4))/B(v)-a_n-a_{n-1}.

The exact pair density-conjugation identity in the Lean file proves this rearrangement (complex real/imag components separately). Direct expansion:
a_n=(3 pi G/4)(v+2) sqrt(v(v+4))(1+O(v^-2))
=(3 pi G/4)(v²+4v+O(1)); a_{n-1}=(3 pi G/4)(v²−4v+O(1)). Therefore the conjugation diagonal correction is O(1), and

    a_n=a n²(1+O(1/n)), a=12 pi G,
    W_n=b n^{4/3}(1+O(n^-2/3)), b=4^{4/3} c>0.

Identical rates apply to the reflected negative-v tail. The finitely many central sites and their boundary conditions change N by O(1) after rank cuts. Since W_n→∞ and the edge form is nonnegative, the tail Friedrichs form has compact embedding in ell²; the original positive selfadjoint realization from the cited model differs by only the fixed finite joins/boundary conditions. The spectral counting in the positive-frequency sector is consequently discrete with finite ranks. This proof uses no continuum replacement of its dispersion.

## 2. Uniform geometric-block bracketing to o(omega)

Let N_tail(omega)=rank 1_{[0,omega]}(sqrt(Theta_tail)), with fixed single tail. At high omega we prove

    N_tail(omega)= ∫_0^∞ F_omega(t) dt + o(omega),

    F_omega(t)=(2/pi) asin(min(1,
          sqrt((omega²-b t^{4/3})_+) /(2 sqrt(a) t))).

Define F(0)=1. Derivation, including the error needed to preserve the subleading coefficient:
- Remove the initial O(sqrt(omega)) sites from the asymptotic tail; their count and the rank-one joining edge cost o(omega).
- The part n>C omega^{3/2}, for C fixed sufficiently large depending on b, has W_n>omega² and nonnegative kinetic form. It has zero counting rank after deleting its joining edge, another rank-one difference.
- Partition the remaining interval into consecutive integer blocks with endpoints growing by factor 1+eta, eta=(log omega)^-2. There are O(log³ omega) interfaces. Removing each edge changes the form by its positive rank-one quadratic term a_n|u_{n+1}-u_n|²; finite-rank interlacing bounds the total counting difference by the number of joins. No assumption of independent blocks in the actual quantum evolution is required.
- Within each block, all positive coefficients vary by a relative O(eta) from a n², b n^{4/3}; indeed the underlying errors at n≥sqrt(omega) are O(omega^-1/3), smaller than eta. Bound from below and above by constant coefficients in the block. For a block of M sites the Neumann path difference with constant A,W has exact eigenvalues W+4 A sin²(pi j/(2M)), j=0,...,M−1. Thus its count differs by at most one from M times the clipped arcsin fraction. This finite block formula is obtained by reflecting the discrete cosine eigenvectors at the endpoints; the half-grid cos(pi j(k+1/2)/M) has the listed second-difference eigenvalue and is a complete orthogonal basis.
- Since the constant bounds can in turn be bounded pointwise along the block by replacing a,b by (1±C eta)a,(1±C eta)b, the full count is sandwiched between the lattice sums of F_omega for these shifted constants up to O(sqrt(omega)+log³ omega). The phase fraction is monotone decreasing in t, so sum versus integral costs O(1). The omitted low interval count is O(sqrt(omega)), and the chosen high cutoff exceeds the phase turning point for all perturbed constants.
- The explicit expansion evaluated below is uniform when positive a,b vary near fixed values; changing them by O(eta) changes the result by O(eta omega log omega)=o(omega). This closes both terms of the Weyl asymptotic.

The key discrete kinetic factor is 4 A sin²(theta/2), not A theta² all the way down to low n. The saturated zone of size O(omega) contributes to the second term, so simply integrating the WDW local momentum would give the wrong constant.

## 3. Exact asymptotic integral

Put t=omega z, z_*=(2 sqrt(a))^-1 and T=b^-3/4 omega^{1/2}. The phase fraction becomes

    f_T(z)=(2/pi) asin(min(1,
             (z_*/z) sqrt((1-(z/T)^{4/3})_+))).

Let f_infty use the square-root factor 1. Subtract the small-angle term (1/(pi sqrt(a) z)) sqrt(1-(z/T)^{4/3}) on z≥z_*. For fixed z below z_*, f_T→1 and it is bounded by 1; for z≥z_*, the subtracted remainder converges pointwise to (2/pi)[asin(z_*/z)-z_*/z] and is dominated by that integrable function. Thus

    ∫_0^∞ f_T dz =
      z_*+(2 z_*/pi)∫_1^∞[asin(1/u)-1/u]du
      +(1/(pi sqrt(a))) ∫_{z_*/T}^1 sqrt(1-u^{4/3}) du/u + o(1).

The integral in the second term is 1-pi/2+log 2, from the exact antiderivative u asin(1/u)+arcosh u. The third integral is

    log(T/z_*) + (3/2)(log 2-1)+o(1),

since with q=u^{4/3}, the correction is (3/4)∫_0^1(√(1-q)-1)dq/q, equal to (3/2)(log2-1) by the substitution h=√(1-q). These estimates are uniform for z_* in any fixed positive compact interval. Exact combination:

    N_tail(omega)
       = omega/(pi sqrt(a)) [
            (1/2) log omega - (3/4)log b
            +(7/2) log 2 + (1/2)log a - 1/2] + o(omega)
       = alpha omega [log(omega/beta) - 1] + o(omega),

    alpha = 1/(2 pi sqrt(a)) = 1/(2 pi sqrt(12 pi G)),
    beta = b^{3/2}/(128 a).

All logarithms can be taken of omega rescaled by sqrt(G); beta includes exactly the same units. By the actual APSV constants,

    b^{3/2}=16 (pi G)^{3/2} ell0³ gamma³/(3^{3/2} K²),
    K²=8/(27 sqrt(3)), ell0³=16 pi²,
    beta=(3/16) pi^{5/2} gamma³ sqrt(G).

No fitted parameter. For illustrative gamma=0.2375, alpha sqrt(G)=0.02592116832548878, beta/sqrt(G)=0.043940682242130935. The original Eq. (5.3) reported finite-data fitted alpha sqrt(G)≈0.0259272 and beta/sqrt(G)≈0.04412. The integrated asymptotic naturally reproduces their scale while analytically fixes the leading coefficient and the integrated second constant; the numerical fit's uncertainty is not a rigorous asymptotic error bar. Do not infer a pointwise eigenfrequency spacing expansion from only the two-term integrated law. A formula for individual gaps needs an additional uniform transfer/phase quantization theorem.

## 4. Physical sectors and consequences

Their orientation-symmetric H_epsilon uses lattice L_{|epsilon|} union L_{-|epsilon|}. For generic 0<|epsilon|<2 these are distinct, and the parity constraint identifies the reflected two lattices, leaving one full two-tailed weighted Jacobi problem. Thus physical positive-frequency count is 2 N_tail(omega)+o(omega). For exceptional epsilon=0 or 2 the two lattices coincide; parity reduction leaves one tail, with finite changes only near v=0, and count N_tail(omega)+o(omega). This gives the factor-of-two generic multiplicity analytically; the leading and second coefficients are independent of the offset in either case. A vanishing v=0 weight at epsilon=0 is excluded from the physical norm and changes only the central block, not either term.

For p_phi=+H (in hbar=1 units), physical atomic frequencies have the equivalent counting formula above, so the n-th frequency obeys omega_n ~ n/(s alpha log n) with s=1 exceptional or s=2 generic. Every finite energy band consists of genuine square-summable physical states. Mean spectral density on relative windows [omega,c omega], c>1 fixed follows immediately by subtraction:

    [N(c omega)-N(omega)]/[(c-1)omega]
     = s alpha [log(omega/beta)-1+c log c/(c-1)] +o(1).

In particular the mean frequency gap shrinks logarithmically and the corresponding mean-scale scalar-clock period grows logarithmically. This is a mathematically controlled spectral density statement, not a first-principles proof of all localized coherent-state recollapse periods or approximate periodicity for arbitrary states.

As another spectral invariant, the true positive-frequency heat trace on each fixed physical superselection sector satisfies, as t→0+,

    Tr exp(-t H) =
      (s alpha/t)[log(1/(t beta))-gamma_E]+o(1/t).

Indeed integrate the counting function by parts and put x=t omega. The exact gamma integral ∫_0∞ x e^-x log x dx=1-gamma_E cancels the -1 in the Weyl law, with the stated remainder controlled by bounded low frequencies and the o(omega) high-frequency bound. This is an actual trace of the physical scalar-clock generator, not the kinematical volume operator or a WDW scattering trace.

## Status

The algebraic Lean leaves establish normalization, finite density-conjugation and edge form identities. The compact embedding, rank bracketing, exact phase-space integration and physical-sector multiplicity are analytic. The original model is retained unchanged; no claim of individual gap asymptotics, eigenfunction volume localization per level, interaction-dependent corrections or physical recollapse dynamics beyond its actual selected homogeneous quantization.
