[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original open LQC: true Gaussian physical spectral packets generically have infinite mean volume

CP13 continuation of `open-lqc-physical-clock-boundary.md`, source Vandersloot [arXiv:gr-qc/0612070](https://arxiv.org/pdf/gr-qc/0612070), Eqs. (71)–(79) and the explicit Gaussian profile (81), actual positive volume expression (80). The prior packet rigorously established the limit-circle boundary and true eigenstate volume moment threshold. Here we upgrade finite spectral sums to genuine infinite Gaussian spectral packets on any fixed self-adjoint realization of that actual lattice operator. This is not a claim about the numerical cutoff peak or a new quantization. The finite Lean leaves verify algebraic interference/cancellation; the uniform coefficient bounds and analytic Fourier sum are analytic.

## 1. Actual discrete frequency states and uniform WKB coefficients

From the preceding exact recurrence analysis, in a tail v=4n with fixed offset,

    p_n=n+1/2,
    q_n=g n^{1/3}+z B(4n)/A,
    g>0,
    S(n)=(3/2)√g n^{2/3}+(g^{3/2}/24)log n.

For an actual eigenstate with positive squared frequency z=omega², the original weighted wavefunction at that tail obeys

    ψ_z(n)=n^-1/3[c_+(z)e^{iS(n)}+c_-(z)e^{-iS(n)}+O_z(n^-2/3)].

We need justify summing the WKB limits over infinitely many actual eigenstates: an unspecified O_z is not sufficient. For normalized eigenstates in the physical B norm, B(4n) comparable to n^-1 gives pointwise |ψ_z(n)|≤C n^{1/2}. Its finite difference flux p_{n-1}(ψ_z(n)-ψ_z(n-1)) has bound C n^{3/2}.

Use the exact WKB flux basis M_n from the prior packet; its first row is O(n^-1/3), second O(n^1/3), constant nonzero limiting determinant. Its inverse first-column bound is C n^{1/3}, second-column bound C n^-1/3. The original WKB residual has explicit dependence on z: R_n≤C (1+|z|)n^-4/3, because the only energy term q_n−g n^{1/3}=z B(4n)/A is O(|z|/n). Thus its true coefficient transfer equation has perturbation norm at most C Z n^-5/3 with Z=1+|z|. All constants here are uniform in z, for n above some fixed threshold of the original tail, because the approximate basis is independent of z.

Choose N_z of order L Z^{3/2}, where fixed L sufficiently large. Then sum_{n≥N_z} C Z n^-5/3≤C' L^-2/3, bounded uniformly, and the individual matrices are uniformly close to identity. The finite-n normalized eigenstate pointwise and flux bounds give

    ||c(N_z)|| ≤ C [N_z^{1/3} N_z^{1/2}+N_z^-1/3 N_z^{3/2}]
                ≤ C N_z^{7/6} ≤ C Z^{7/4}.

The summable coefficient product is bounded uniformly for n≥N_z, so both actual leading coefficients obey |c_±(z)|≤C Z^{7/4}. Moreover the tail ordered product estimate yields

    ||c(n)-c(infinity)|| ≤ C Z^{7/4} Z n^-2/3 = C Z^{11/4} n^-2/3.

For fixed-threshold≤n<N_z, simply use normalized eigenstate pointwise bound plus the just proved coefficient bound. Since n^{2/3}≤C Z and n^{1/3}|ψ_z(n)|≤C N_z^{5/6}≤C Z^{5/4}, we get the same polynomial bound, after increasing its constant. Hence the following uniform true eigenstate expansion holds for all tail n above a fixed threshold and every positive eigenvalue of any fixed extension:

    ψ_z(n)=n^-1/3[c_+(z)e^{iS(n)}+c_-(z)e^{-iS(n)}+r_z(n)],
    |c_±(z)|≤C (1+z)^{7/4},
    |r_z(n)|≤C (1+z)^{11/4} n^-2/3.

The same estimates apply on the other tail, with its own fixed offset and asymptotic coefficients. No large-order asymptotic of the eigenfunctions near the central bounce has been assumed; their genuine norm suffices to initialize the far tail.

## 2. Genuine physical Gaussian spectral sum

Fix any self-adjoint extension of the original fixed-lattice scalar-clock operator, as required by the limit-circle theorem. Its compact Hilbert-Schmidt resolvent yields an orthonormal physical positive spectrum {ψ_j,omega_j²}, counting multiplicities; in particular

    sum_j (1+omega_j^4)^-1 < infinity.

The exact positive-frequency unitary solution for an actual normalized Gaussian profile is

    Ψ(n,phi)=sum_j d_j exp(i omega_j phi) ψ_j(n),

where d_j may be any actual discrete spectral coefficients with |d_j|≤C exp[-a(omega_j-omega_*)²] for some a>0, including phases such as exp(-i omega_j phi_*). This is the correct discrete-spectrum analogue of the source's Gaussian frequency profile (81) after choosing the actual extension. More generally all the arguments below work if the coefficients have any fixed positive exponential-frequency decay with an appropriate polynomial factor. The norm is finite and time-independent by the spectral theorem. For a Gaussian the sum of |d_j| times any fixed polynomial in omega_j times exp(T omega_j) is finite for each finite T, because of the Hilbert-Schmidt eigenvalue estimate above.

By the uniform WKB coefficient bound, on each infinite tail one may sum the actual asymptotic expansion absolutely and with dominated uniform remainder on any bounded strip of complex phi. Thus

    Ψ(n,phi)=n^-1/3 [
       C_+(phi) e^{iS(n)}+C_-(phi)e^{-iS(n)} + O_phi(n^-2/3)],
    C_±(phi)=sum_j d_j c_{j,±} exp(i omega_j phi).

For Gaussian spectral coefficients these functions are entire in complex phi, by uniform absolute convergence of the function and every differentiated series on bounded strips. The actual weighted norm sum defines Ψ componentwise, so the expansion corresponds to its physical volume wavefunction, not a formal spectral distribution. For merely exponentially decaying coefficients the functions are holomorphic at least in an open strip containing the real axis.

## 3. Generic-time mean volume divergence for true Gaussian packets

Assume the physical state is nonzero. Group any degenerate frequency subspaces: the leading coefficients of their vector sum are its genuine WKB coefficients on each tail, by linearity. If all leading functions on all tails were identically zero, uniqueness of the Fourier transform of the corresponding finite complex atomic measure on the real frequencies would force every grouped coefficient to vanish. (Equivalently integrate each exponential over a long time Cesaro window to isolate its distinct frequency.) But every nonzero eigenstate of the actual difference equation has at least one nonzero pair of tail coefficients. Thus all grouped vectors would vanish, contradiction. At least one analytic leading function is nontrivial; its real zeros have no finite accumulation. The exact clock times at which *all* leading coefficients on *all* tails happen to cancel are contained in this discrete zero set.

At every other clock time, the physical dyadic moment argument from the preceding packet applies to the actual Ψ tail, since its O_phi(n^-2/3) remainder is now uniform in n. In particular for nonzero leading amplitude at a tail

    ∑_{N≤n≤2N} n^p B(4n)|Ψ(n,phi)|²
     ~ (K/4)(|C_+|²+|C_-|²)∑_{N≤n≤2N} n^{p-5/3}.

Positive physical volume moment diverges for every p≥2/3. The source's mean |v|/physical volume p=1 is therefore infinite for all real scalar times except possible isolated cancellation times, even for its genuine discrete spectral Gaussian analogue after a legitimate extension choice. This is not a claim about a chosen finite-dimensional numerical volume truncation: it is a statement about the exact infinite-volume observable.

If at a special scalar time all leading coefficients vanish, the uniform remainder gives Ψ(n)=O(n^-1), and B|Ψ|²=O(n^-3). Hence every p<2 moment (in particular mean volume p=1) is finite at that time; this does not establish that such a cancellation time exists in every Gaussian profile. Fractional moments p<2/3 are finite at every finite scalar time and can serve as bounded-growth diagnostics together with volume quantiles and the peak. These observations distinguish a well-defined normalized state and an unbounded observable whose domain may fail to be stable under its exact physical clock flow.

## Scope and original physical interpretation

The theorem now covers genuine rapidly converging Gaussian spectral superpositions, not only finite spectral sums; it therefore directly addresses the physical class invoked in Eq. (81) once the prior missing discrete measure/extension is specified. It does not assert that the original continuum Fourier integral defines such a lattice state without modification, nor invent a source extension choice. It also does not say the finite numerical simulations of a sharply localized peak are necessarily incorrect or that effective curvature-induced bounces disappear. A tiny norm tail can dominate an unbounded first moment. The physical distinction is the fixed-lattice infinite-volume domain issue, which is absent in the positive-curvature confining k=1 model studied in the separate packets. Full nonlinear matter coupling, clock extension choice and possible physically preferred bounded/renormalized volume observables remain separate questions.
