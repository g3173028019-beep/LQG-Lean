[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# One physical zero rigging from three genuinely different measurements

**Hamiltonian and scope.** A is one self-adjoint realization of the original orientation-even LQC difference-constraint with negative exponential matter potential, not an effective bounce or a frozen finite matrix. Use the true compact-scalar preparations k_j and two standing domains A_U,A_V of the [sharp-window construction](lqc-actual-constraint-sharp-zero-rigging.md). The necessary input there is the two-sided linear sharp mass for every nonzero finite preparation in the unmatched domain, and the matched domain's finite inverse-square moment. Those are available for 0<a<c or a>c, including the source slope λ_s=1. The critical slope a=c is not claimed. The result below removes a *regulator choice* from the positive sector construction; it does not remove the extension choice or prove uniqueness across all sequences of resolutions.

## Exact spectral representation and a shape-independent limit

For f in the previously constructed dense smooth test space, let μ=μ_f^A be the actual spectral measure of A and F(r)=μ([-r,r])/(2r). For all r>0, 0≤F(r)≤B_f: the established local bound controls sufficiently small r, and total auxiliary norm controls the rest. More precisely B_f can be taken uniformly on each finite-dimensional family of preparations in its coefficient norm. Vectors Av in the test space also have this bound and F(r)→0 by the sharper O(r) spectral estimate. Cross terms follow by polarization.

The ordinary exponentially damped group average D(ε)=(1/(2π))∫exp(-ε|t|)〈f,exp(itA)f〉dt has exact integral representation

    D(ε) = (1/π)∫ ε/(E²+ε²) dμ(E) = ∫₀∞ w(s)F(εs)ds,
    w(s)=(4/π)s²/(1+s²)²,           ∫w=1.

This follows by Tonelli and integration of 2s/(1+s²)² from |E|/ε to infinity. No regularity of the actual spectral measure, including any ordinary density at zero, was assumed. More generally any even, nonnegative, differentiable decreasing-on-the-positive-axis kernel K with integral one, sK(s)→0 at infinity, and ∫|-2sK'(s)| |log s|ds finite has exactly the same representation with w(s)=-2sK'(s). This includes a Gaussian energy-resolution window (Gaussian damping in group time). The original sharp window need not be differentiable and is used directly for comparison.

Write M_L^R(F)=L⁻¹∫₀ᴸ F(R exp(-u))du for any fixed R>0. Translating u by log s changes the unnormalized integral by at most B_f min(L,|log s|): only two end intervals of equal length remain and their integrals both belong to [0,B_f min(L,|log s|)]. Therefore

    |M_L^R(D)−M_L^R(F)| ≤ (B_f/L)∫w(s)|log s|ds.

This is a uniform finite-resolution estimate. In the ordinary Abel case the moment equals (4/π)∫₀¹[-log s]/(1+s²) ds=4G/π with G Catalan's constant, by s↦1/s on the upper half of the integral. Two fixed R choices also differ by O(B_f |log(R₁/R₂)|/L). The same conclusion holds simultaneously for all admissible shapes, without extracting a new sequence for each. This is regulator independence *after logarithmic resolution averaging*, not convergence of the original unsmoothed quantities.

## Third measurement: the original constraint's inverse half-power

The spectral theorem, with the exact open/closed endpoint convention, also gives

    || |A|^(-1/2) 1_{r<|A|≤R} f ||²
      = 2F(R)−2F(r)+2∫ᵣᴿ F(s)ds/s .

This may be checked separately for an atom below r, at r, strictly inside, at R, and above R; the 1/|E| on the left is the *square* of the critical inverse-half weight, not 1/E². With r=R exp(-L), the critical auxiliary norm squared divided by 2L differs from M_L^R(F) by at most B_f/L. For a true unmatched k≠0 the unnormalized inverse-half norm squared grows between positive multiples of L, whereas in the matched domain it stays finite because k∈Dom |A_V|^(-1). Moreover k∈Dom |A_U|^(-p) for 0≤p<1/2 by integrating the upper linear mass, and k∉Dom |A_U|^(-1/2). The exponent here is exact for these actual preparations.

Take any common finite-Gram cluster subsequence of M_L^R(F) as L→∞, obtained once on all countably many generators. The sharp-energy measurement, exponentially or Gaussian-damped **physical constraint group** averages, and the logarithmically normalized critical inverse-half norm give the same Gram form on that one sequence by the uniform bounds and polarization. Vectors in A D∞ are still null and its finite source quotient is strictly positive with infinite dimension. In the opposite matched realization all of the same compact preparations have zero normalized form. Absolute continuity near zero, uniqueness independently of the log-resolution sequence, equality with the separate incoming-flux Hilbert norm, and the critical potential slope remain unproved.

**Kernel receipts.** `LQCExponentialLogRiggingAverage.lean` checks exact translation telescoping and the first-moment estimate on *every* discrete log grid and every finite nonnegative normalized shift mixture. `LQCExponentialCriticalSpectralWeight.lean` checks the per-spectral-point inverse-half cutoff identity (including endpoints), arbitrary finite signed spectral sums, the bounded endpoint mismatch, and the unapproximated positive Poisson shell. Tonelli, continuous integrals, and the unbounded operator spectral theorem above are analytical steps.
