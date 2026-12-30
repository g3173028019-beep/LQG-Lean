[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Full symmetric zero windows and fractional inverse thresholds

The [positive-energy proof](lqc-actual-positive-band-density-and-threshold.md) directly controls the *whole* symmetric physical window, even when the type of the negative-energy spectrum is not known. This observation is important if the experiment measures the ordinary sharp or Gaussian approximation to δ(C), not only the positive spectral half.

For any compact-clock source F, any self-adjoint completion A, and sufficiently small ε>0, take E=h=ε in the positive-energy resolvent bound. The cutoff time T=ε⁻¹ᐟ² is valid; no exchange of fixed-E and shrinking-width limits is made. For |e|≤ε the spectral kernel obeys (e−ε)²+ε²≤5ε². Thus, writing Π_ε=1_[−ε,ε](A), one gets the dimension- and extension-independent-in-form bound

    ∥Π_ε F∥² ≤ C_I √ε ∥F∥².

Here C_I depends on the chosen finite scalar interval and physical parameters, not on the volume support of the source. The shifted-center estimate also bounds the centered Abel response from above since (e−ε)²+ε²≤3(e²+ε²) on the entire real line. Dyadic summation, or spectral layer-cake integration, implies a genuine global fractional inverse bound ∥|A|^(−s)F∥≤C_{I,s}∥F∥ for every 0≤s<1/4 and all sources on I, with no boundary regularity assumption on the chosen extension.

Now suppose A=A_U and F≠0. If the first nonzero Taylor coefficient of the actual normalized mismatch B_F(z) has order m, the [anchor projection series](lqc-entire-band-one-clock-anchor.md) starts at k=m. The preceding uniform bound on the *anchor* window gives ∥Π_ε L∥≤C ε^{1/4}, hence

    ∥Π_ε F∥ ≤ C ε^{1/4} Σ_{k≥m} ε^k ∥b_{F,k}∥ ≤ C_F ε^{m+1/4}.

This vector argument remains valid when the anchor measure has unknown negative singular components; it does not pull a norm bound through an operator-valued measure as though it were a scalar. The lower estimate is already present on (0,ε). Thus the full symmetric group-averaging window satisfies

    c_F ε^{2m+3/2} ≤ μ_{A_U,F}([−ε,ε]) ≤ C_F ε^{2m+1/2}.

As a result |A|^{−s}F exists for s<m+1/4, and does not exist for s≥m+3/4. For the latter use the integral of r^{−2s−1} μ([−r,r]); even at equality its displayed lower bound is logarithmically nonintegrable. Nothing is concluded about the precise transition inside that half-unit interval. Multiplying the spectral weight by exp[−(e/ε)²] keeps the same upper and lower powers: split the integral into the central window, doubled windows with rapidly decreasing Gaussian factors, and a fixed-distance exponentially small tail. Physical normalization by the same 1/ε multiplies both estimates by the same power.

Choose one finite-window source matched by one regular reflection U, unmatched by another V, in the [explicit control construction](lqc-whole-compact-source-spectral-matching.md). The ratio of the actual *symmetric sharp* responses for this unchanged preparation is at least c/ε, including at a=c. The same lower ratio applies to the ordinary Gaussian group average. For the normalized positive Abel average, the matched result equals (ε/π)(∥A_U⁻¹F∥²+o(1)); the unmatched result is at least c√ε already from the positive side. Its ratio to the matched one is therefore ≥c'ε⁻¹ᐟ². These results do not say the absolute unmatched average has a finite nonzero numerical limit; they do prove an operational asymptotic separation for the ordinary two-sided regulators, not solely a mathematical difference in extension domains.

The targeted Lean 4.37.1 leaf `LQCExponentialTwoSidedThresholdRigging.lean` verifies the exact displaced and symmetric kernel comparisons, the fractional moment exponent gap and the positive relative-window power comparison. The full operator spectral bounds and layer-cake arguments are analytic.
