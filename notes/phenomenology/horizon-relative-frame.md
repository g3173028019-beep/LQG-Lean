[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The cost of losing the relative frame in two separated horizon-region measurements

Take the same actual ordinary-SU(2) mixed invariant puncture word, two positive macroscopic shares r,s and discarded bath as [the common-frame readout](horizon-separated-readout.md). Suppose there is no relative rotation reference: independently Haar-twirl each extended local spin space before local detection. After that procedure all the surviving mutual information is exactly the **classical mutual information of the two total-spin radii**, already at finite size. It is not zero in general and it is not the information of two aligned vector readouts.

At the macroscopic limit let q=√(rs/[(1−r)(1−s)])∈(0,1), the magnitude of the anticorrelation. In local unit-variance coordinates let R,S be the lengths of correlated three-dimensional standard Gaussians. The independent-frame information tends to I(R:S); the common-frame value is −(3/2)log(1−q²). Their *positive* difference is exactly
```
 common − independent =
   E[ κ coth κ − 1 − log(sinh κ/κ) ],       κ=q R S/(1−q²).
```
For weak correlation the vector readout gives (3/2)q²+O(q⁴), while the independently twirled readout gives only **q⁴/2+O(q⁶)**. In the sequential near-complementary limit q↑1, taken *after* the fixed-share large-word limit, the independent-frame information is −(1/2)log(1−q²)+EulerGamma−1+o(1), saving only one of the three leading Gaussian half-logarithms. These statements do not describe a physically different Chern–Simons level, or the exactly complementary finite system with no bath.

## Why only the two labels remain at finite size

In the decomposition of the AB reduced state with magnetic spins h/2,k/2, the C trace yields a scalar multiple of the ordinary AB total-spin projector Π_l in each allowed channel l of h⊗k, times the identity on the two multiplicity factors. The coefficient is n_C(l)/[(l+1)D], D the total singlet multiplicity. Independent local averaging replaces Π_l by (l+1)I/[(h+1)(k+1)], by Schur's lemma. Consequently each conditional normalized block is now a product of maximally mixed states; labels h,k are locally orthogonal and exactly readable. Their joint law is
```
 p(h,k)= n_A(h)n_B(k) Σ_(l in h⊗k) n_C(l)/D .
```
The channel sum includes the actual triangle and parity rules. Relative to the *true* product-identity weights of the blocks its density x_hk is the ratio of two Haar integrals. In the numerator take (χ_h/(h+1))(χ_k/(k+1)) times the normalized C character product; denominator is D/d_total. Thus x_hk≤O(1) uniformly, including rare extreme labels. The central saddle in the previous note now gives, for u=(h+1)/√V, v=(k+1)/√V bounded and t=1−r−s,
```
 x_hk→t^(−3/2) exp[−(u²+v²)/(2t)] sinh(uv/t)/(uv/t).
```
This is the exact angular average over two independent orientations of the unconstrained free block Gaussians reweighted by their sum. Since x log x is bounded on the actual compact range and the free radial variables are tight, the true two-label relative entropy against the free product converges. Subtracting the two likewise convergent marginal relative entropies proves convergence of the exact finite mutual information to I(R:S), without inferring entropy convergence from weak convergence alone.

## Missing angular information and limiting regimes

In the standardized Gaussian joint law, conditional on R and S the relative direction cosine x has probability proportional to exp(−κx) relative to uniform on [−1,1]. Each single orientation and each single radius are originally independent by rotational symmetry. The mean logarithmic angular likelihood ratio is κ coth κ−1−log(sinh κ/κ), strictly positive for κ>0. The chain rule gives the displayed gap.

Against independent Maxwell radii the exact joint density ratio is
```
 (1−q²)^(−3/2) exp[−q²(R²+S²)/(2(1−q²))]·sinh(κ)/κ .
```
It equals 1+q²(R²−3)(S²−3)/6+O(q⁴) in the required integrated expansion. The Gaussian factor controls all Taylor derivatives on a sufficiently small |q| interval against the free measure, using 2RS≤R²+S². Equivalently expand the likelihood times its logarithm under that domination; log(sinh κ/κ) and its derivatives introduce only polynomial/exponential Gaussian-integrable factors. E R²=3 and E R⁴=15, so the leading score has zero mean and unit squared mean. Normalization cancels the linear terms of relative entropy, giving q⁴/2 and, by evenness, O(q⁶).

Finally the difference between the angular loss integrand and log(2κ)−1 is 2κ/(exp(2κ)−1)−log(1−exp(−2κ)). As q↑1 it tends to 0 in probability. It is uniformly integrable: on κ≤1 its excess is controlled by a constant plus (−log R)_++(−log S)_+ for q≥1/2, whose two fixed Maxwell marginal laws have bounded squared log moments; on κ≥1 it is bounded. Therefore the mean gap is −log(1−q²)+1−EulerGamma+o(1), using 2E log R=2−EulerGamma−log 2. Subtract from the common-frame value for the announced near-complementary result.

**Verification.** Native stock 4.37.1 RotatingHorizonFrameReadout e43ed3d0fea4 checks the finite magnetic trace normalization, directional score and actual three-component moment coefficient. The group averaging, entropy and asymptotic limits are analytic.
