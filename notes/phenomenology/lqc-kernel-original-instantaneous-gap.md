[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Full finite-form lower gap on the original LQC coefficients, machine-checked at arbitrary wall scales

Two further directly checked Lean leaves make the harmonic counting and final finite source gap explicit. No continuum-limit approximation or sampled matrix eigenvalues enter either proof.

* `LQCExponentialDyadicPhysicalWeights` specializes the chain geometry to the **literal** site weight b_n=1/n, neighbor conductance w_n=n+1/2 and resistance s_n=1/w_n. It proves every dyadic band M≤n<2M, M≥1, carries total weight between 1/2 and 1, that the complete prefix 1≤n<2^k carries at most k, and that s_n≤b_n for n≥1.
* `LQCExponentialInstantaneousPhysicalGap.physical_gap` is the finished arbitrary-support finite inequality. Write U_n=X_n+iY_n, N²=Σ_{n=1}^L |U_n|²/n, W=Σ P_n|U_n|²/n and E=Σ(n+1/2)|U_{n+1}−U_n|² on these L sites. If 2·2^k≤L+1, P_n≥0 and P_n≥1 at n≥2^k, then

      N² ≤ [4(k+1)+1]W + 2(k+1)² E.

  The terminal link to U_{L+1} is included. The theorem selects the actual outer anchor, bounds the complete low-volume mass, and controls the remaining tail by the actual diagonal wall. It does not presume a ghost value at zero. Arbitrary finite-support fields are covered by extending by zero to encompass the anchor band if necessary.

The first [two modules](lqc-original-volume-chain-lean-certificate.md) provided the ordered-ring arbitrary-array estimate, including both real and imaginary components. These two kernel-check the explicit scale constants and source weights over rational finite arrays. Passage to real/complex amplitudes at each fixed finite support follows by continuity of the finite quadratic forms: one may use the rational step wall 0 below 2^k and 1 beyond it, which the true wall dominates, so no exact rational representation of exp(2aφ) is assumed. In the original operator Θ+q exp(2aφ)N² take 2^k≥exp(a|φ|)/√q in the past and k minimal with that property; thus k=O(1+|φ|). The fixed positive coefficient c²=12πG in front of E is restored at this last normalization. Closure on the full positive form yields the inverse O((1+|φ|)²) estimate used in [the actual zero-spectrum proof](lqc-negative-exponential-no-zero-point-spectrum.md). This last closure/spectral theorem remains analytic; the arbitrary finite physical source bound and constants no longer do.
