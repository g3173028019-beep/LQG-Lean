[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Dilute marked Poisson process from the ORDINARY signed EPRL vacuum strip

In full-six-wilson-perron-and-return.md the true vacuum return growth of the homogeneous, unmarked Lorentzian EPRL strip with h=0 was determined for g=1+γ², k/g¹⁶→τ. There is a more physical multicut conclusion: the rare excursions of the intermediate spin network become independent isolated events, even though at finite γ the actual amplitude-history weights are real SIGNED and the transfer was not assumed positive. This is not a stochastic postulate, independent sampling of foam faces, or repeated laboratory projective measurement.

Use the physical counting spin-network basis, keeping the genuine internal Lorentz integrations, side-tag identities and r sums in each individual band. At cuts i=1,…,k−1 record the entire nonvacuum basis label, or zero for the vacuum. For real basis T=T†, normalize the product of ordinary one-way magnetic matrix entries between vacuum endpoints by Z_k=<0|T^k|0>. These are the actual spin-resolved path amplitudes, not products of squared entries. Their normalized signed total mass is one when Z_k>0, which holds in this regime. On the finite lattice of cuts this entire signed measure approaches in TOTAL VARIATION an independent dilute Bernoulli marked law. After rescaling cut i to i/g¹⁶, it converges weakly on bounded time intervals to a positive marked Poisson process of rate

    C_* = 6(c₀/v₀)^8 S,   S=Σ_(n≥1)(n+1)^18/n^32 .

Each event has one of the six real valence-four Wilson-star labels x uniformly, with doubled spin n of probability (n+1)^18/(S n^32), independently for each event. In particular its effect is at ONE intermediate cut; propagation of a continuous nonvacuum run for two or more consecutive cuts has vanishing total absolute weight on this scale. The six locations, or disjoint sets of spins/times, have the usual independent Poisson thinnings. In particular no-event mass tends to exp(−C_*τ). This concerns the full physical fixed-exterior spin strip at large Immirzi, not a real-time nucleation law in interacting continuum gravity.

## Exact rank-one vacuum factorization, with all other sectors retained

Write a=T_00>0, b=(1−P₀)T|0>, D=(1−P₀)T(1−P₀), B=||b||² and ξ=B/a². From the previous full-space result g¹⁶ ξ→C_*>0 and the positive discrete law p_γ(m)=|b_m|²/B converges in total variation to the marked Wilson law above. Crucially also δ=||abs_entry(D)||/a→0. Here abs_entry is the counting-basis operator with entries |D_mn|, NOT the positive modulus (D†D)^(1/2). Indeed |D_mn| is dominated by the absolute-longitudinal post-finite-tag-contraction kernel in compact-physical-transfer-arbitrary-interior-depth.md. That nonnegative majorant has the same uniform norm cutoff C_h K^(−1/400). At fixed cutoff, each nonvacuum matrix entry in the majorant vanishes at large |γ|, by the actual wedge bound in full-band-high-immirzi-and-depth-crossover.md and finite counts, even if one takes the fixed-r subtotal absolute before the r sum. In fact the preceding coarse g-power argument applies directly to this majorant on the nonvacuum block. This step cannot be replaced merely by D→0 in operator norm if one wants control of all signed histories. The positive majorant also justifies the expansions and regrouping below at each finite depth.

With endpoints vacuum, any spin history decomposes into disjoint maximal runs of excited intermediate cuts, separated by at least one vacuum cut. Divide its weight by a^k, not Z_k yet. A run of ℓ≥1 marked cuts m₁,…,m_ℓ contributes exactly
     
    b_(m₁) D_(m₁,m₂)…D_(m_(ℓ−1),m_ℓ) conjugate(b_(m_ℓ))/a^(ℓ+1)

up to reversing all matrix-entry conventions, with no D for ℓ=1. All distinct runs multiply exactly because the intermediate vacuum space is rank one. An isolated mark has the positive weight ξ p_γ(m) even at finite γ. Summing absolute values over the marks of a length-ℓ run is ≤ξ δ^(ℓ−1) by the nonnegative operator abs_entry(D) and the ℓ² vector |b|. Thus the total absolute mass of all paths containing at least one long run, divided by a^k, is bounded by

    k ξ δ/(1−δ) [1+ξ/(1−δ)]^k .

To verify, mark a possible long-run starting time, allow any positive length ≥2 there, and overcount the remaining nonoverlapping runs by independent possible starting times with the sum of all length weights. At k ξ bounded, δ→0 makes this o(1), including any negative interference in these histories.

For paths consisting solely of isolated cuts the exact amplitude divided by a^k is just the product of ξ p_γ over occupied marks, subject to no adjacency. If one allows all subsets instead, one obtains the finite positive product partition (1+ξ)^(k−1); after normalization this gives Bernoulli odds ξ independently on every cut and mark law p_γ. The product probability of an adjacency is at most (k−2)(ξ/(1+ξ))²=o(1) (zero for fewer than two cuts). The positive normalizations remain between positive constants and a fixed upper bound for bounded k ξ. Combining both comparisons and then renormalizing by the REAL Z_k proves total-variation convergence to this product law on the original lattice for every joint sequence of finite bounded τ. In particular the signed negative variation tends to zero, rather than simply cancelling in the return partition function. No such positivity was asserted for arbitrary parameters, arbitrary boundary states or a different time-refinement scaling.

## Continuum event picture and finite area mark

On lattice spacing g^(−16) the Bernoulli success probability is asymptotic to C_* g^(−16). Ordinary independent rare-event convergence gives the marked homogeneous Poisson law. Equivalently for a bounded continuous nonnegative test f(time,mark), the product Laplace functional is the product over cuts of [1−p_occ Σ_m p_γ(m)(1−exp(−f(i/g¹⁶,m)))]; take logarithms and Riemann sums. The error from replacing p_γ by the explicit limiting countable mark law is O(k p_occ ||p_γ−p_*||₁)=o(1). Lattice-to-continuous event times converge weakly, NOT in total variation to continuous real times.

The sum of all measured intermediate spin-unit areas therefore has, in this joint limit, the compound-Poisson characteristic function
     
    exp{ C_* τ [ S^(−1) Σ_(n≥1) (n+1)^18 n^(−32)
                           exp(i t 2 sqrt(n(n+2))) − 1 ] } .

The mark is a real four-edge Wilson loop of area 4 sqrt(j(j+1)), not four independent elementary emissions. This distributional result does not require swapping unbounded moment limits. The exact finite Lean recurrence checks the no-adjacent-points partition; the small independently enumerated real-matrix replay checks signed-run multiplicativity and the absolute bound, deliberately using some negative entries to expose spurious Markov replacements. The physical marked-law conclusion uses the established whole-band majorant and six-star spectral/area computation, and is analytic, not a full formalized path measure.