[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Intrinsic rectangular-simplex metric and its physical area calibration

This adds a local metric reconstruction to the original ALM conserved-old-color geometric observables of alm-unmarked-exact-shape-matter-correlation.md. Unlike a dynamic four-edge flux Gram matrix, this observable is genuinely conserved in that sector. It is a metric estimator with a stated geometric domain, not an independent universal identification of area with volume.

## Exact inverse and consistency condition

Take a nondegenerate Kuhn tetrahedron with coordinates 0, (a,0,0), (a,b,0), (a,b,c), and positive squared side stretches A=a², B=b², C=c². The actual doubled face vectors (cross products) have squared magnitudes AB, BC, A(B+C), C(A+B). Restrict to the small-anisotropy rectangular sector with all normalized A,B,C in [1,4/3]; then both first-face products are strictly smaller than both last-face products. Reverse chain direction if necessary so A≤C. Writing the four sorted squared doubled areas as U,V,W,X, the actual equations are

    U=AB, V=BC, W=U+D, X=V+D, D=AC.

Conversely, positive U,V and common positive excess W-U=X-V=D provide a necessary AND sufficient condition for this rectangular-chain realization (with the intended pair order). Indeed

    A=sqrt(UD/V), B=sqrt(UV/D), C=sqrt(VD/U).

All three roots are positive, AB=U, BC=V, AC=D, A≤C follows from U≤V, and substituting the four original face equations gives exactly W,X. The roots are unique; the only ignored ambiguity is reversing the chain's two endpoints, which does not change its unlabeled intrinsic Euclidean simplex. The six squared edge lengths as an unlabeled metric configuration are A,B,C,A+B,B+C,A+B+C with the indicated Kuhn adjacency. The determinant of the three chain-edge vectors is abc, so the metric volume estimate is

    V_met = (U V D)^(1/4)/6.

No assignment of embedding axes, vertex ID, or sign of oriented flux is required for these intrinsic quantities. The result uses the rectangular chain model. It is not true that the four face areas uniquely determine an arbitrary nonrectangular tetrahedron.

The equality of the two excesses is an actual consistency constraint on the four measured area squares. It is not generally preserved by integer spin rounding, so it must be tested or projected rather than assumed at finite k.

## Rounding and projection onto realizable metrics

For arbitrary nearby sorted positive U',V',W',X' fix the two small-face entries. Minimize the exact squared residual in the large entries over a single fitted excess d:

    (W'-U'-d)^2+(X'-V'-d)^2
      = 2[d-(W'+X'-U'-V')/2]^2 + [(W'-U')-(X'-V')]^2/2.

Thus D'=(W'+X'-U'-V')/2 uniquely minimizes this objective; the two corrected large entries U'+D',V'+D' have opposite signed residuals. This is a least-squares result at fixed U',V', not a claimed maximum-likelihood fit under an arbitrary experimental noise model.

Write e for a common upper bound on each of the four absolute errors in squared doubled areas. Sorting cannot increase the sup-norm errors: if all four labeled errors are ≤e, each order statistic lies between its original counterpart minus and plus e. The fitted D' satisfies |D'-D|≤2e and is positive whenever D>2e. The fitted area quadruple is then exactly realizable; the small-anisotropy separation persists when the original gap exceeds 2e. The three root formulas above reconstruct its metric. Their continuity is uniform on compact positive product sets bounded away from all degenerations.

For actual integer spin old colors j=round(k a_f), a_f>0 the normalized doubled-area amplitude (the full physical area constant is restored below), the normalized squared area is j(j+1)/k². Writing epsilon=j-k a_f, |epsilon|≤1/2, the exact identity

    j(j+1)-k² a_f² = k a_f(2epsilon+1)+epsilon(epsilon+1)

gives bounds -1/4≤j(j+1)-k² a_f²≤2k a_f+3/4. These apply to the actual single-edge SU(2) area Casimir, not to a substituted area proportional to j. Hence with uniformly bounded a_f the fitted metric has e=O(1/k).

When e/u,e/v,2e/d≤1/2, the elementary bound |log(1+s)|≤2|s| gives

    |log(V'_met/V_met)| ≤ e/(2u)+e/(2v)+e/d

for original u=U,v=V,d=D. Each of log A, log B and log C has absolute change at most e/u+e/v+2e/d, by the three root formulas. These are uniform relative error estimates in every cell with normalized products in a common compact positive set. In physical units if the single puncture area is kappa sqrt(j(j+1)), normalized doubled squared areas are j(j+1)/k² after division by (2 kappa k)²; squared stretches must be multiplied back by 2 kappa k and volumes by (2 kappa k)^(3/2). A microscopic-refinement-plus-large-spin interpretation requires the corresponding semiclassical scaling of kappa relative to the physical cell area; no fixed Planck-scale arbitrarily small large-spin tetrahedron is asserted.

## Positive relational observable and limitation

On the old graph all four original single-edge area Casimirs are mutually commuting. Their positive functions, including the sorted-product fit and its positive-domain spectral cut, are bounded on a chosen finite old-color sector. The original ALM local constraint preserves the four old-edge j labels. Thus the fitted intrinsic metric spectrum and fitted volume estimator commute exactly with the local scalar source and, with the previously specified sector-covariant self-adjoint realization, with scalar-time evolution. Under a residual graph automorphism the list of local estimators is permuted; a sum of these local estimates or a joint histogram with conserved scalar charge is therefore independent of all vertex addresses. The noncommuting internal AL volume is NOT replaced in the original scalar Hamiltonian.

For the repeated rectangular torus of the previous construction, normalized cell metrics stay in a fixed compact positive range as k increases; the fitted side stretches converge uniformly to the supplied classical metric data and the fitted cell volume has uniform relative O(1/k) error. When summing over any number of cells with positive original volumes, the same uniform relative error bounds the total fitted volume, because the sum is a positive volume-weighted mean of cell relative errors. At finite spin there is no assertion of exact inter-cell matching, and no equality to the true AL volume on the inserted special-loop sectors. This supplies an intrinsic, spectrally accessible calibrated metric of the original physical data, against which the dynamical internal geometry can subsequently be compared. It does not close that dynamical comparison or the general physical continuum-limit problem.

**Verification.** ALMUnorderedMetricCalibration.lean checks the original face-area pairing and metric product equations, the fourth-power volume relation, the exact least-squares residual decomposition, uniqueness and residuals, uniform gap perturbation, positivity and the exact two-sided Casimir rounding inequality. The real positive-root inverse, uniform logarithmic bounds, sector-dependent operator identification and semiclassical scaling arguments are analytic.
