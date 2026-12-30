[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# No costless collective curvature pattern on the genuinely contracted ring chain

For the complete connected dual chain of packet 237, the **entire** finite-N weak-curvature response satisfies, with bounds independent of N,
    .000440 ||κ||² < κ^T D_N κ < .001847 ||κ||²    (κ≠0).
Thus correlated choices of arbitrarily many small deficits do not evade the curvature damping in this particular family. The uniform and staggered bulk signals can also be computed, not just bounded. For κ_i=κ or (−1)^iκ,
    lim_{N→∞} κ⃗^T D_N κ⃗/(N κ²) =
      [0.001086409,0.001086411]     uniform (meaning the value is in this interval),
      [0.001241891,0.001241893]     staggered.
Both use the original full interfaces, not fixed or postselected shapes. In particular uniform curvature is less expensive and alternating curvature more expensive than N isolated rings (D_0≈.001143492).

After eliminating each ordinary 197-dimensional block, the direct curvature cost is D_0 I. The full real correction is the real bilinear contraction of the physical seam source map with the inverse normalized complex seam Hessian; its norm is at most the squared source map norm divided by 1−.818. Each seam receives at most two incident ring sources, and each ring contributes at most one source of each interface type. Applying |z+w|²≤2(|z|²+|w|²) and the actual two whitened source bounds of packet 237 gives squared source norm ≤2(.0000228230+.0000411117). The direct uniform lower bound after subtracting the entire possible correction exceeds .000440. In particular this is a bound on every real profile, not an extrapolation from two Fourier vectors.

For the two explicit infinite-chain tests write P=−2 Re S on both interfaces of one positive ring, and u=K^T H^(−1)e_h, with K the full two-interface derivative. Consider a periodic cell consisting of a positive ring and its opposite. On a source constant under translation by that pair, the residual real interface Hessian is 2 Re S=−P. For the same intrinsic rim curvatures the actual oriented spin residuals change sign under complex conjugation; hence the combined source on each seam is 2i (2/3) Im u up to common sign. For staggered curvatures it is 2(2/3) Re u. Dividing the scalar contraction by the two rings per period gives
    D_uniform = D_0 − (8/9)(Im u)^T P^(−1)(Im u),
    D_staggered = D_0 + (8/9)(Re u)^T P^(−1)(Re u).
The respective positive shifts are 0.0000570822977145 and 0.0000983990288130 to the digits shown. The exact dyadic Schur enclosures from packet 237 are carried through a separate 10×10 rational inverse and analytic perturbation bound; the final widths above are dominated by the original rounding of D_0, not by a thermodynamic extrapolation. For open ends, the average response to either periodic pattern converges to this infinite-period value: truncate the uniform Neumann expansion at a finite walk length; only a fixed number of boundary rings then differ, and the remaining norm tail is uniformly geometric. One never imposes a periodic identification on the actual finite spin-foam ball.

As one operational normalization, put κ_i=40/sqrt(N) or (−1)^i40/sqrt(N) on each actual finite ball. First take λ→∞ at fixed N, then N→∞. The limiting full marked/flat modulus is approximately **0.41932 versus 0.37027**, giving an order-one collective readout with each individual normalized source tending to zero. The underlying complexes are long in the *dual* adjacency sense: repeated interfaces can share the primal edge BC. Their number is not a spacelike proper separation, and the order of limits does not imply uniform finite-λ errors at specified N(λ), let alone isotropic four-dimensional refinement or a universal continuum gap.

Verification: EPRLCollectiveCurvatureCost.lean proves the elementary source summation and exact global scalar margins. The rational replay obtains the real collective modes from the already validated original-wedge Schur matrix; the chain limit is the analytic nearest-neighbor argument above.
