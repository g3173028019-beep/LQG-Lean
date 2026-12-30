[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Fixed-Planck rare quantum-area dynamics of the genuine positive zero-base EPRL sector

The exact original bare strongly growing cone(C_p*C_m) sector with all exterior and global base labels zero has a true positive one-step radial/vertical spin-chain representation. Its original normalized transfer converges to the vacuum projection as transverse width p grows; this does not produce a smooth nonzero-area continuum by itself. Resolve the underlying **nontrivial rare physical excitations** at fixed Planck area: derive their exact leading rate and dominant finite physical spin marks, and a controlled marked-Poisson limit of the actual original conditional ring dynamics in a rare-event count of its discrete steps. No area eigenvalue or Newton constant is shrunk, and no external excitation fugacity is inserted. This is not an identification of that step clock with Lorentzian proper time or a proof of a noncollapsed quantum gravity continuum.

## True rate and finite spin maximizers from the actual vertex row

Write A_p for the genuine zero-base segment operator normalized only by A_triv^p. Its physical cut states are exactly j∈(1/2)N with all p radial spins equal, as proved before. The exact nonnegative vacuum row is
 A_p(0,0)=1,   v_(p,j)=A_p(0,j)=d_j [t_j]^p,    t_j= sqrt(d_j) A_j/A_triv >0, j>0.
 Here A_j>0 is the genuine full original active triangular-loop normalized vertex (the only allowed vertical spin at a vacuum-to-j transition is j); d_j=2j+1 is the exact true face weight. No semiclassical saddle approximation is involved. Its triangle-cycle formula and the new sharp spherical contraction give
 t_j <= 1−δ <1
 with the proved actual uniform δ: the triangle trace is bounded by d_j times product of transfer operator envelopes, and its normalized three bivalent identities contribute d_j^-3/2. The extra sqrt(d_j) then cancels precisely that factor. All other links are the actual trivial φ factors and the strict nonzero-link gap applies. The previous original triangular full vertex decay, A_j<=C d_j^(-3/2−η) for any fixed η<1/2, gives t_j→0 as j→∞. Consequently the true number
 τ=max_(j>0) t_j ∈ (0,1)
 is attained on a nonempty finite set J_* of actual nonzero eigen-spin values. There is a strictly smaller supremum τ_2<τ outside this set, since t_j→0. We do not guess which spin maximizes it; this is an exact characterization in terms of finite-spin genuine uncut vertex integrals. Let C_* = Σ_(j∈J_*) d_j²>0. The squared vacuum row norm is
 ||v_p||²=Σ_(j>0) d_j² t_j^(2p) = C_* τ^(2p) [1+O((τ_2/τ)^(2(p−4)))].
 To see the controlled remainder use the convergent actual width-four row sum Σ d_j² t_j^8<∞ and bound t_j^(2(p−4)) by τ_2^(2(p−4)) on the complement. This is a fixed-physical-spin asymptotic in transverse number of original simplices, not a large-spin asymptotic.

## Actual eigen-equations give the true probability and distribution of a rare exit

Decompose the actual nonnegative selfadjoint compact transfer with respect to its vacuum state and orthogonal nonzero label space,
 A_p=[[1,v_p^T],[v_p,C_p]].
 The sharp original vertex comparison gave ||A_p−|0><0|||_HS≤C θ^(p−4), θ=1−δ<1. In particular ||C_p|| and ||v_p|| tend to zero; denote ε_p=C θ^(p−4). Let ρ_p>=1 be its simple true top eigenvalue and ψ_p=(x_p,y_p) the normalized strictly positive Perron vector, with x_p>0, y_p on nonzero spins. The exact two block equations give
 y_p = x_p R_p v_p, R_p=(ρ_p I−C_p)^-1,
 ρ_p−1 = v_p^T R_p v_p.
 The inverse exists for sufficiently large p since ρ_p>=1 and ||C_p||≤ε_p. Also ρ_p=1+O(ε_p) and R_p=I+O(ε_p) in operator norm by the elementary Neumann estimate. In particular
 ρ_p−1=||v_p||²[1+O(ε_p)],
 1−x_p²=||R_p v_p||²/(1+||R_p v_p||²)=||v_p||²[1+O(ε_p)].
 These are statements about the actual true eigen-equations with the entire allowed nonzero spin block retained. They do not assume a two-level truncation or a factorized state.

The actual reversible original spin chain from the exact positive ring weights has transition P_p(j,j')=A_p(j,j')ψ_p(j')/(ρ_p ψ_p(j)), with stationary π_p=ψ_p². Its probability of leaving vacuum in one step is exactly
 a_p=1−P_p(0,0)=1−1/ρ_p.
 This is strictly positive for each finite p and satisfies the exact leading law
 a_p ~ C_* τ^(2p),    π_p(j>0)~a_p.
 Thus the actual rare-event scale is dynamically calculated by the local original triangular amplitudes and the genuine full operator, not inserted by hand as a face chemical potential. It is exponentially small at fixed physical G,gamma.

Conditional on a vacuum departure, its mark j>0 has the exact probability
 r_p(j)=v_(p,j) (R_p v_p)_j / (v_p^T R_p v_p).
 The numerator is nonnegative, because this is the original positive Markov probability. The ℓ1 difference to v_(p,j)^2/||v_p||² is O(ε_p): apply Cauchy to Σ_j |v_j [(R_p−I)v]_j| and use the denominator relative bound above. The normalized row squares then converge in total variation, by the finite-maximizer tail estimate, to the finite mark law
 r_*(j)=d_j²/C_* if j∈J_*, zero otherwise.
 Every such mark is an actual nonzero physical area a_j=8 pi G gamma sqrt(j(j+1)) at fixed positive G and gamma. The limiting mark distribution lives on a finite subset of genuine discrete area eigenvalues; it is not a continuous classical area field. The uniqueness of a maximizing j and its numerical identity remain to compute.

## Actual excursions are isolated in the large-width limit

When the stationary/renewal chain has just left vacuum, its distribution on nonzero labels is the r_p above. The exact probability of remaining nonzero for at least r further steps, conditional on that departure (r>=1), is
 [v_p^T C_p^r R_p v_p]/[ρ_p^r v_p^T R_p v_p].
 To verify, transform the killed Markov chain restricted to nonzero states by the actual multiplier y_p=x_p R_p v_p; it becomes C_p/ρ_p, and the initial distribution r_p cancels the same factors. The expression is nonnegative and bounded by O((||C_p||/ρ_p)^r) using Cauchy and the already proved R_p≈I. In particular the true chance of more than a single nonzero radial step is O(ε_p), and the actual excursion length has expectation 1+O(ε_p). The chain returns to the vacuum almost surely; the bound on the killed powers itself suffices. The genuine vertical spin on departure and return is exactly the nonzero radial mark j (because the other cut has spin zero and the actual three-spin invariant enforces k=j). On the vanishing-probability longer excursion configurations other allowed true k occur, but these have not been artificially removed; they are bounded by the actual block operator. Hence a typical limiting marked excursion carries one isolated radial cut excitation with its two adjacent vertical faces of the same finite physical area mark.

## Renewal limit from the actual original chain, and finite physical ring control

Start the actual positive Markov chain at vacuum. Before the next departure it stays there with probability 1−a_p per ordinary step; therefore its waiting time T_p (on positive integers) is geometric(a_p), and its exit mark has exactly law r_p independent of that waiting time. After an excursion returns to vacuum the strong Markov property yields an independent copy of the same waiting/mark/excursion cycle. This renewal structure is in the actual original conditional spin dynamics, not the imposition of a random excitation model. For any t≥0,
 Pr(a_p T_p>t)=(1−a_p)^floor(t/a_p) → e^(−t),
 while a_p times the excursion duration tends to zero, and r_p→r_* in total variation. The independent renewal waiting times therefore converge on any finite number of excursions to independent exponential(1) intervals and independent marks of law r_*. They give a rate-one marked Poisson point process of the true radial/vertical area excursions on the rescaled counting clock a_p×(number of original segment steps). Tightness on each bounded clock interval follows for example by bounding the number of departures by the process with only geometric waiting times and no excursion durations: that renewal count is the number of successes in independent Bernoulli(a_p) trials over the corresponding number of steps, with uniformly bounded mean on bounded scaled intervals. Thus the full locally finite point process limit is controlled, not merely its mean rate. The actual stationary initialization differs from starting at vacuum in total variation π_p(j>0)~a_p→0, so has the same marked limit.

This conclusion is also accessible from large **finite original rings**, not only an abstract infinite-chain construction. Normalize A_p by ρ_p, write S_p=P_(ψ_p)+R'_p (rank-one top projection plus orthogonal spectral remainder), so ||R'_p||=q_p→0 and ||R'_p||_HS=O(ε_p) by the vacuum-projection estimate and the positive ground-vector closeness. For an observed consecutive path of r≥1 ordinary original segments in an even finite ring of length m≥4 with m−r≥1, its actual probability is proportional to the product of r S_p entries times (S_p^(m−r))_(last,first). In the genuine stationary Markov chain the final factor is ψ_p(last)ψ_p(first); the product of ground vector ratios telescopes. Summing absolute path measure differences reduces, using nonnegativity and summing intermediate labels, to
 Σ_(a,b)(S_p^r)_(a,b) |(R'_p^(m−r))_(b,a)|
 <= ||S_p^r||_HS ||R'_p^(m−r)||_HS = O(ε_p q_p^(m−r−1)).
 Here ||S_p^r||_HS≤||S_p||_HS is uniformly bounded for large p, and the normalized ring denominator Tr S_p^m differs from one by at most ||R'_p||_HS² q_p^(m−2). Thus the total variation of the actual finite-ring restricted path law and the stationary chain restricted path law tends uniformly to zero for such r,m as p→∞, even r of order a_p^-1. The single cut r=0 follows directly by the positive spectral trace tail. Consequently choose a sequence of genuine finite even rings with m large enough to contain any given bounded rescaled time window plus an unused segment: the marked Poisson limit is a limit of their actual original conditioned radial/vertical histories with full unmeasured original segment spin sums. No exterior Gaussian, interior stopping projector or modified spin weight is needed. Conditioning b=0 remains explicit throughout.

At the ordinary combinatorial clock physical area occupation goes to vacuum in this sector; on its **dynamically derived rare-event counting clock** the original finite-Planck quantum excitations have a well-defined nontrivial discrete mark process. This is an exact fixed-area dynamical scaling result rather than an asserted smooth nonzero-area metric. The number a_p does not specify a physical proper time per segment. The unrestricted global-base sum could favor other sectors, and a noncollapsed metric four-volume refinement needs substantially different geometric and quantum control. Lean EPRLFixedAreaRareEvents verifies the actual vacuum Schur normalization, moment/rate identities and simple block bounds; the finite-spin row asymptotic, spectral reduction and renewal/finite-ring limits above are analytic consequences of exact original positive spin transfer and the sharp spherical gap.
