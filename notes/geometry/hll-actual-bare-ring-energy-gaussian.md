[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The bare cylindrical Wilson ring has vanishing weight in every narrow physical-energy band

For the original fixed-ℏ signed gravity-plus-massless-scalar source on successively finer periodic cubic graphs, the exact spectral distribution of one unchanged fundamental Wilson ring, divided by its standard deviation, converges to the standard Gaussian. Its standard deviation is at least 2m√N. Consequently any energy interval of width o(√N), even one whose center is chosen adaptively with the graph, captures vanishing probability. A diverging second moment alone would NOT prove this: it could have come from a tiny high-energy tail. The connected-moment argument below rules that out for this actual physical packet.

N is the side of the periodic lattice, M=N³. Keep β, κ, ℏ and the scalar unit and Gaussian width fixed. Ψ_N is the single straight closed z-Wilson character, all other spins trivial, tensor product centered scalar Gaussian; Ω_N is the all-trivial gravity assignment with the very same scalar. These are actual Gauss states. Ψ_N is a compatible family under the same standard gravity subdivision and scalar Gaussian embeddings used in [the finite-time single-loop result](hll-actual-single-ring-finite-clock-volume.md). H is the signed full [Han–Liu (2.55)–(2.68)](https://arxiv.org/pdf/2101.07659v1), without scalar potential or cosmological term. The two initial source means are zero: full spatial inversion fixes the initial vectors and reverses the signed algebraic source. Every finite source power on these test vectors is well defined. At finite N the spectral measure uses an actual self-adjoint extension of that source.

## Compact connected defects in the actual source

The uniform radius-four localization of each H_v has already been proved directly for the expanded Lorentzian K commutators as well as the Euclidean and scalar terms. For any fixed number r of local letters, local moments are bounded independently of N: elementary spins can grow by at most nine per letter, scalar Hermite occupation by at most two, and there are only finitely many local summands per site. In both initial states, disjoint endpoint-neighborhood components of an ordered local word factor exactly. Once definite edge spins are chosen, the Peter–Weyl endpoint tensors are products over vertices (singlets along the selected loop, trivial elsewhere) and the scalar factors are independent. Each disjoint component must separately return its edges to their initial spin block in the expectation.

For clarity define the ordered connected coefficient of a fixed r-tuple of site operators by the ordinary partition formula: sum over set partitions π the coefficient (−1)^(|π|−1)(|π|−1)! times the product of block moments, keeping the original order inside every block. Summing over all site labels gives exactly the rth **classical cumulant of the single self-adjoint H** in its spectral measure. If the endpoint-overlap graph of a tuple breaks into two disconnected components, then every subset moment splits between them, so its connected coefficient vanishes. To see the last statement without assuming commutation within a component, use commuting formal nilpotent tags t_i, t_i²=0. The coefficient of ∏ t_i in the log of Σ_S ⟨ordered word on S⟩∏_(i∈S)t_i is the partition formula. A disconnected tuple factorizes that polynomial into the two subset-moment polynomials, so its log has no mixed coefficient.

In Ω_N a connected r-tuple has O(M) placements at fixed r and its value is a function only of relative site offsets; for all sufficiently large N there is no wrap ambiguity for its short connected cluster. Thus κ_r(Ω_N)=M c_r for r≥2 with fixed finite c_r. In Ψ_N the same tuple value agrees EXACTLY with the background unless its union of endpoints meets the Wilson ring (or a changed vertex tensor). Connected tuples affected by the ring lie in a fixed-radius tube about it, with only O_r(N) possible placements, not O_r(N³). In fact translation along the straight ring makes the defect per longitudinal layer constant once the torus exceeds the fixed cluster radius. Hence
```
κ_r(Ψ_N)−κ_r(Ω_N) = N d_r                  (fixed r, sufficiently large N).
```
No infinite Taylor/cumulant series is required. In particular with c=c₂≥0 and d=d₂,
```
s_N²=Var_(Ψ_N)H = N³ c + N d .
```
The [exact 4N orthogonal one-plaquette positive-volume outputs](hll-actual-refinement-volume-birth.md), at the known modulus m>0, imply s_N²≥4N m² at every N≥5.

## Spectral dichotomy and Gaussian concentration

* If c>0, then s_N∼√c N^(3/2); every normalized cumulant of order r>2 vanishes since the unnormalized cumulants are O_r(N³).
* If c=0, do **not** assume all local H_v annihilate Ω_N. Because the covariance radius is finite, however, the full periodic variance of the background is exactly N³ c=0 for all sufficiently large N, not merely o(N³). Thus H Ω_N=0 as a full source vector (its mean is zero). Its entire spectral law is then a point mass, so all its higher cumulants are exactly zero as well. In this branch s_N=√d √N with d≥4m² and all ring cumulants are O_r(N), so their normalized orders r>2 again vanish.

The dichotomy avoids guessing whether the adjoint Lorentzian ordering creates an extensive vacuum fluctuation. Which coefficient c is present matters for the sharper rate exponent, but **not** for the following result. The normalized moments converge to the standard Gaussian moments by the finite moment–cumulant identities, and the Gaussian moment problem is determinate. Therefore H/s_N in the actual state Ψ_N converges in distribution to N(0,1). This argument is insensitive to extension choices agreeing on every algebraic power.

If w_N/s_N→0, then
```
sup_(a∈R) ⟨Ψ_N,1_[a−w_N,a+w_N](H) Ψ_N⟩ → 0.
```
Weak convergence to a continuous Gaussian upgrades convergence of distribution functions to uniform convergence; the maximum Gaussian mass of a vanishing-width interval vanishes. Since s_N≥2m√N this applies in particular whenever w_N=o(√N). Conversely the centered window [−q s_N,q s_N] captures the ordinary Gaussian probability 2Φ(q)−1 in the limit. As an equivalent clock read of the same full state with physical units restored, at τ=tℏ/s_N the complex return amplitude tends to exp(−t²/2) and the return probability to exp(−t²). The strictly positive volume component supplying the lower spread is not a scalar vacuum offset.

This is not a proof of a gap around zero in spec(H), nor a denial of [fixed-energy topological multiplicity](hll-actual-sharp-energy-topological-area.md). It says that this exact finite-area *bare cylindrical preparation* has asymptotically negligible overlap with every narrow, including fixed, total-energy window. A bounded-energy refinement proposal that retains substantial overlap will have to alter the physical state/identification, rather than projecting this same undressed fundamental loop with an order-one success rate.

**Formal scope.** The companion core target covers the volume/line cluster scaling bookkeeping, exact vanishing of mixed cumulants of a split scalar-moment polynomial in the elementary template, the variance lower-bound constants, and the power margins used in the two alternatives. The general finite-order connected-cluster, measure-determinacy and uniform distribution-function arguments are analytic.
