[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# First eigenshift of the full EPRL band: six real Wilson stars and a sharp long-depth scale

This is for the original 24-simplex body-diagonal band with all equatorial h=0, ordinary d face measure, unit intertwiners, unbounded slice Hilbert space and actual full Lorentz integrations. Let g=1+γ², λ₀=v₀^24, n=2j and d=n+1. Fix the real orientation-compatible Wilson basis from uncut-strip-vacuum-wilson-tail-and-moments.md. Write |x,n> for its normalized spin-j loop around a valence-four vertex x on the actual 14-vertex link. The six such vertices are 3,5,6,9,10,12, with distinct four-edge supports. Denote by c₀ the positive uncut triangle coefficient fixed in pachner-vacuum-scalar-obstruction.md, namely g² U_(n/2)→c₀ d^(3/2)/n⁴ for each positive integer n.

**Full first spectral result.** On the entire slice, not a preselected Wilson subspace, the positive simple leading eigenpair at sufficiently large finite |γ|, with vacuum scalar product of ψ_γ chosen positive, obeys
     
    g⁸(ψ_γ−|0>) → Φ=(c₀/v₀)^4 Σ_(x valence 4) Σ_(n≥1) (n+1)^9/n^16 |x,n>    in ℓ²,
    g¹⁶(ρ_γ/λ₀−1) → ||Φ||² = 6 (c₀/v₀)^8 S ,
    S=Σ_(n≥1) (n+1)^18/n^32 = Σ_(q=0)^18 binom(18,q) ζ(32−q).

The qualitative fixed-h full norm limit and reflection sign audit were already in full-strip-reversal-and-immirzi-limit.md; the local strong-γ BV, triangle and active-cell estimates are likewise inherited. This result uses them to identify the first actual excited wavefunction, its positive spectral shift and joint observable, rather than counting these established inputs as discoveries. For the genuine homogeneous one-way k-band vacuum return Z_k and ANY joint sequence |γ|→∞, k/g¹⁶→τ finite,
     
    Z_k/λ₀^k → exp(6(c₀/v₀)^8 S τ).

For k/g¹⁶→∞ this quantity diverges. This is an interior-edge strip at fixed punctures in spin units and strong Immirzi parameter, not the physical finite-γ large-spin continuum limit. At large |γ| its first repeated-band correction therefore occurs around depth (1+γ²)^16, not depth (1+γ²)^48 inferred from the much smaller direct single-band vacuum return correction.

**What is actually seen at the middle slice?** Condition the real 48-cell vacuum-to-vacuum middle measurement on a nonvacuum spin configuration. The limiting state on that sector is the coherent normalized vector Φ/||Φ||, whose spin-network measurement picks one of the six loop locations with equal 1/6 probability and then doubled spin n with probability (n+1)^18/(S n^32). The half-spin probability is between 0.99999965575 and 0.99999965577 (exact rational bounds in replay), not exactly 1. Arbitrarily high n still occur: the limiting conditional spin-unit area is 2 sqrt(n(n+2)), so its own tail is asymptotic to [2^13/(13S)] K^(−13). This explicit rare-event law does not assert convergence of unbounded high moments under a freely exchanged limiting order.

## First identify the exact small support in every magnetic/spin sum

Set b_γ=(I−P₀)T_γ|0>. In one emission half the input and h are completely zero. Each side tetra has spins (0,m_xy,r_x,r_y), with unique unit invariant if admissible. Hence m_xy=0 if r_x=r_y=0; if exactly one radial spin is nonzero, the output m_xy equals that sole radial spin. Any nonvacuum output requires a nonempty radial support R. Its excited four-cells are EXACTLY the union of the stars in the link of all x∈R, since a cell over triangle xyz contains all three radial faces U V x,U V y,U V z; if these three vanish, all its remaining slice edges also vanish. The 6 degree-four stars arise from rank-two subsets of the four original coordinates, and a maximal link flag contains exactly one rank-two subset, so these six four-star supports are disjoint. The remaining eight vertices have degree six. It follows that every nonempty nonminimal support meets AT LEAST SIX cells (not five). Exactly four occurs solely for R={x} at one of the six valence-four vertices. The full actual bitmask census and finite kernel certificate verify these counts on the real link.

When R={x}, write r_x=n/2>0. The state on the outgoing slice is exactly |x,n>, the q=4 physical Wilson loop. Each of the four active 4-simplices has precisely its original three-cycle U_(n/2), the other twenty its all-zero vertex v₀; each coupling cup is unit normalized. The internal face contributes d and the four half-face dimensions together contribute d². Thus the EXACT sum of all four-cell contributions to b_γ is
     
    b_(4)=λ₀ Σ_x Σ_(n≥1) d³ (U_(n/2)/v₀)^4 |x,n> .

In particular this is a positive amplitude in the real loop conventions, not a sign assumption for other configurations. Its entries follow from the exact special term in the ordinary unprojected vacuum/Wilson amplitude. Distinct labels in this expression are orthogonal physical states.

## Why the other, unbounded spin configurations cannot change the coefficient

Compute ||b_γ−b_(4)||² using two genuine emission halves meeting along the same nonzero measured seam. Subtract the four-cell radial summands in EACH half first, leaving at least 6+6=12 active four-cells in every term. This 48-cell foam is genuinely clamped: each 4-simplex has a zero exterior tetra at its corresponding vacuum endpoint; its active graph lies in the other K4. Each internal face has valence ≥3 (in fact ≥4): radial face incidence is four or six in its own band, and each seam triangle lies in two link triangles on each side. The remaining internal tags are unit trivalent or bivalent. Apply the previously established UNIFORM spin-summed clamped active-cell bound of strong-immirzi-edge-density.md, pachner-vacuum-scalar-obstruction.md and physical-polymer-pressure.md: on a fixed support with N active 4-simplices the absolute physical spin sum is ≤C Γ^(−4N)(1+log Γ)^C, Γ=max(1,|γ|). Its local opposite-matching estimate keeps the dyadic spin gains while extracting at least four powers per active cell; the clamped K4 cubed Hölder weights allocate the single actual d_f over its valence-many local factors. The hypotheses matter: arbitrary varying exterior labels or a subcomplex with unbounded four-valent tags would not permit this shortcut. Here the finite number of support patterns and the seam inequality m≠0 only reduce an absolute sum. Thus ||b_γ−b_(4)||=O(Γ^(−24)(1+log Γ)^C). This is a bound on the entire Hilbert-space remainder, not just each frozen outgoing matrix element.

The uniform uncut triangle bound is U_(n/2)≤C d^(−5/2)log²(2+d) Γ^(−4) and g²U_(n/2)→c₀ d^(3/2)/n⁴. The ℓ² components of g⁸ b_(4) are dominated after squaring by C d^(−14)log^16(2+d); no external label cutoff remains. Dominated convergence and the stronger remainder estimate give g⁸ b_γ/λ₀→Φ in Hilbert norm. It follows that g¹⁶ B_γ/λ₀²→||Φ||² for the actual connected B_γ=Z₂−Z₁²=||b_γ||². The same argument gives total-variation convergence of the normalized nonvacuum measurement, not probabilities obtained by squaring each unsewn contributing history. The positive measured law retains all leading cross terms where applicable.

## From emitted state to true eigenvector and depth scale

The one-band vacuum scalar a_γ=Z₁ has a parametrically later direct correction. Vacuum Gauss forces every one of the 14 radials to carry the SAME j; the closed oriented sheet has 24 true U_j factors. By physical-vacuum-surface-tension.md its exact expression is
     
    a_γ/λ₀ = 1 + Σ_(n≥1) d^14 (U_(n/2)/v₀)^24 .

Hence g^48(a_γ/λ₀−1)→(c₀/v₀)^24 Σ_(n≥1)d^50/n^96, using the same summable uniform triangle estimate. In particular this direct correction is negligible at g^(−16).

On the nonvacuum subspace the full T_γ compression D_γ tends to zero in norm. The isolated leading positive eigenvalue (full-band-high-immirzi-and-depth-crossover.md) solves the exact Schur equation
    
    ρ_γ = a_γ + <b_γ,(ρ_γ−D_γ)^(−1)b_γ> .

Its first correction is therefore B_γ/λ₀, not an independently fitted coupling; (I−P₀)ψ_γ=<0|ψ_γ>(ρ_γ−D_γ)^(−1)b_γ. The normalized vector's loss on its vacuum coordinate is O(||b_γ||²), which does not affect the first g⁸ scale. These identities prove both eigenpair limits. With the actual spectral leading normalization Z_k/ρ_γ^k→1 uniformly over k≥1 as |γ|→∞, yielding the explicit joint formula. This does not claim either a uniform gap as exterior punctures are summed or validity at finite observed Immirzi values.

SixWilsonPerron.lean checks the complete physical single/pair star census and finite weighting; the exact script checks all 16383 nonempty radial supports, the six distinct Wilson outputs and rational bounds on the limiting half-spin probability. The all-spin integration, spectral perturbation and joint limits remain analytical proofs supplied for independent audit.