[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact nonmonotonic exterior offset spectral flow and multiple physical vertex sectors in original GOP

The original Gambini–Olmedo–Pullin [arXiv:1310.5996](https://arxiv.org/html/1310.5996), Class. Quantum Grav. 31 (2014) 095009, Sec.IV.2.4 after Eq.72, explicitly left open continuity and monotonicity of the actual exterior vertex eigenvalues versus original transverse offset ε∈(0,4ρ]. The source notes that nonmonotonicity could yield multiple sectors with the same eigenvalue and additional observables. We now rigorously settle this question for the original factor ordering: eigenvalues are continuous, **strictly increasing for ρ≤ε≤4ρ**, but every ordered eigenvalue branch is **globally nonmonotonic** due to an exact Neumann-like boundary limit as ε→0. We also prove occurrence of multiple offsets for actual integer-square physical constraint values and common ADM mass, not just for an unspecified spectral parameter. This is an original Dirac vertex sector result; no simultaneous full-graph solution or full Dirac-observable classification is inferred.

## 1. Exact transformed exterior form with true boundary term

Fix ρ>0 and ω=1−2GM/(ℓ_Pl√k_j)>0. Use the exact original exterior positive operator A_(ε,ω)=b^-1(Ω²+ωμ)b^-1 before subtracting D², from Eqs.67–70,103–104; μ_n=ε+4ρn and b(μ)=(√|μ+ρ|−√|μ−ρ|)/ρ. Prior notes gop-vertex-constraint-spectrum.md and gop-exterior-horizon-spectral-accumulation.md proved the actual unique self-adjoint compact-resolvent realization, simple eigenvalues, and near-horizon level law.

Set a∞=1/(4ρ²) and define g_n=μ_n^(1/4) b(μ_n)^-1 φ_n. The exact original ℓ² norm becomes
    N_ε(g)=Σ m_n(ε)|g_n|², m_n=b(μ_n)²/√μ_n.
The source's actual Ω action (Eq.52) changes μ by ±2ρ. In the norm-square expression for Ω on the rescaled φ, each intermediate positive site μ_n+2ρ receives two terms with opposite signs and coefficient μ_n+2ρ to the one-quarter power; since both adjacent μ_n and μ_(n+1) are positive, their sign factors are two. Thus the exact kinetic sum is
    Q_kin,ε(g)=a∞ Σ_(n≥0) √(μ_n+2ρ)|g_(n+1)−g_n|²
                      + a∞ √max(ε−2ρ,0)|g₀|².
The last term is crucial: when ε>2ρ the first downward shifted target ε−2ρ is a strictly positive original intermediate site with only one contribution. For ε<2ρ the original sign factor decouples the target of opposite orientation; at ε=2ρ the target has zero triad and the coefficient vanishes. This reproduces the exact Eq.103–104 off-diagonals and diagonal, including the finite-site contributions. The full true form is
    Q_(ε,ω)(g)=Q_kin,ε(g)+ω Σ √μ_n |g_n|².
All these identities are for the original finite-support core and extend by the established positive Friedrichs closure; no boundary extension is chosen by hand. The original eigenvalues are the generalized Rayleigh quotient Q/N in this exact weighted space.

## 2. Continuity on the positive offset interval and exact upper-half monotone range

For any two offsets in a compact subset of (0,4ρ], the true positive norm weights m_n, the bond coefficients √(μ_n+2ρ) and the potential coefficients √μ_n are uniformly comparable, and their ratios tend uniformly to one when the offsets tend to each other. Indeed the finitely many small n functions are continuous and positive, while the tail coefficients have uniform elementary fractional-power asymptotics; specifically m_n∼μ_n^-3/2. The boundary coefficient √max(ε−2ρ,0) is continuous including at its zero: its change is controlled by a finite-site rank-one form whose norm relative to N is bounded locally because m_0>0 on such a compact interval. Consequently the corresponding form domains, regarded as sequences g, coincide with equivalent norms, and all ordered eigenvalues λ_j(ε,ω) (index j from 1) are continuous by the common-domain minmax principle and these uniform form-norm estimates. This applies through ε=ρ and ε=2ρ; no limit at ε=0 is assumed.

For ε≥ρ, use the exact rationalization
    b(μ)²=2/[μ+√(μ²−ρ²)]  for μ≥ρ.
Thus m(μ)=b(μ)²/√μ is strictly decreasing on [ρ,∞). At larger offset every positive interior bond coefficient, potential coefficient and boundary coefficient of Q increases (strictly for every potential coefficient, since ω>0). Every norm weight decreases strictly. On the common form domain, every nonzero g therefore has strictly larger Rayleigh quotient at ε₂>ε₁≥ρ, due already to the strictly increasing potential and strictly decreasing norm (the kinetic terms are nonnegative). To transfer strictness from Rayleigh quotients to each eigenvalue, take the finite-dimensional first j eigenvector span at ε₂. On its normalized sphere the original quotient difference is a continuous strictly positive function, hence bounded below by some positive number on that compact sphere. Minmax at ε₁ proves
    λ_j(ε₁,ω)<λ_j(ε₂,ω) for all j, ρ≤ε₁<ε₂≤4ρ.
No eigenvalue derivative or numerical branch matching is needed.

## 3. Exact small-offset Neumann-type limit, not the same as ε=4ρ

For 0<ε<ρ (in particular ε<2ρ) split off the first variable g₀. Let N_T,ε and Q_T,ε be the norm and form on n≥1 with only its internal links, no downward boundary term. The exact full pair is
    N_ε(g)=N_T,ε(g_tail)+m₀(ε)|g₀|²,
    Q_ε(g)=Q_T,ε(g_tail)+a∞√(ε+2ρ)|g₁−g₀|²+ω√ε |g₀|².
Here m₀=b(ε)²/√ε∼ε^(3/2)/ρ³→0, the first link stays bounded strictly positive, and the first-site multiplication potential tends to zero. Thus the first site becomes a vanishing-norm boundary variable rather than an ordinary endpoint of the limiting tail.

The tail coefficients, reindexing n=1 as the first tail index, converge uniformly in relative form and norm to those of the ε=4ρ lattice, **but without** its actual lower boundary contribution a∞√(2ρ)|g₁|². Let T^N_(4ρ,ω) be that limiting operator (with precisely the term omitted and all other original coefficients retained); label its ordered eigenvalues ν_j(4ρ,ω). The true tail operator has compact resolvent because the positive potential-to-norm ratio grows like ω μ²; this is the same form compactness argument previously established, irrespective of the removed finite boundary term. Uniform relative convergence and minmax give λ_j(T_ε)→ν_j. We prove that this is also the actual full λ_j(ε→0) limit, rather than assuming a formal Schur elimination at infinite energy.

For the upper bound on λ_j(full), take a first j eigenvector span of the true tail operator, and extend each g by setting g₀=g₁, so its first kinetic link is exactly zero. The added numerator potential ω√ε |g₁|² is at most C√ε N_T(g) because the first tail weight is bounded below. The norm only increases by its nonnegative first-site term. Therefore
    λ_j(full)≤ λ_j(T_ε)+O(√ε).
This is a uniform finite-dimensional variational estimate for fixed j, and in particular all these full eigenvalues are bounded by a constant L for small ε.

For the lower bound, take the actual first j full eigenvector span and normalize N_ε=1. Its Q_ε is at most L. The exact positive first link bounds |g₀−g₁| by a uniform constant, while |g₁|²≤C N_T≤C. Thus |g₀|²≤C_L uniformly on this entire normalized subspace. It follows that N_T=1−m₀|g₀|²=1−o(1), while Q_T≤Q_ε. The tail restriction is injective on this span for small ε, and minmax on that j-dimensional tail subspace gives
    λ_j(T_ε)≤ λ_j(full)/(1−o(1)).
Both estimates prove the *actual* full-operator spectral endpoint limit
    lim_(ε↓0) λ_j(ε,ω)=ν_j(4ρ,ω).
Intuitively the zero-mass boundary variable relaxes to g₀=g₁, removing rather than retaining a positive Dirichlet-like downward term. The precise result is from the minmax inequalities above, not an analogy. No limit value at ε=0 is ascribed to a physical zero-volume state omitted by the original quantization.

## 4. Global nonmonotonicity of every original eigenbranch

Compare the limiting T^N_(4ρ,ω) to the actual A_(ρ,ω) using their reindexed forms. Both have zero downward boundary coefficient. Their norm and all remaining form coefficients are those of offsets 4ρ and ρ respectively. Thus the same strict monotone quotient argument in section 2 gives
    ν_j(4ρ,ω)>λ_j(ρ,ω).
Also the actual A_(4ρ,ω) is T^N_(4ρ,ω) plus the positive lower-site term in its weighted norm, so λ_j(4ρ,ω)≥ν_j(4ρ,ω) by minmax. (Strict interlacing may also be studied, but is not needed here.) Consequently every full original ordered eigenbranch has values larger near ε=0 than at ε=ρ, while it strictly increases from ρ to 4ρ. None can be monotone globally on (0,4ρ]. This rigorously settles the original source's open question after Eq.72. In particular for any λ satisfying
    λ_j(ρ,ω)<λ<ν_j(4ρ,ω)
the continuity and ε↓0 endpoint limit give at least one matching ε_left∈(0,ρ), and the monotone positive interval [ρ,4ρ] gives one unique matching ε_right∈(ρ,4ρ). These two genuine distinct transverse superselection labels have the same original ordered exterior eigenvalue. No numerical branch scans were used.

## 5. Multiple distinct sectors do occur for integer-square physical exterior constraint values

The physical condition is λ=D², D=k_j−k_(j−1) nonzero integer, not an arbitrary target spectral value. We can explicitly establish occurrence of the double-sector phenomenon at common admissible fixed k_j,D,M for exterior vertex states.

For any fixed offset each original exterior eigenvalue grows continuously and strictly with ω>0, as proved in the earlier near-horizon counting note: the added potential is positive and uniformly ≥ωρ²/2 in the original norm, and form domains are common on positive compact ω intervals. The same statements apply to T^N_(4ρ,ω), with the identical norm and potential and only a finite boundary term omitted. Its true eigenvalue counting differs by at most one from the actual A_(4ρ,ω), since the omitted lower boundary is rank one. Therefore the true near-horizon divergence N_ω(E) for any E>1/4 holds for both A_(ρ,ω) and T^N_(4ρ,ω), from gop-exterior-horizon-spectral-accumulation.md.

Fix D²≥1. At ω=1 all sufficiently high ordered eigenvalues in both families exceed D² by compact resolvent. As ω↓0 each fixed-level value becomes <D², using the counting divergence at any E'∈(1/4,D²). Thus for every sufficiently large j there exist unique roots ω_ρ^j and ω_N^j in (0,1) with
    λ_j(ρ,ω_ρ^j)=D², ν_j(4ρ,ω_N^j)=D².
Since ν_j(4ρ,ω)>λ_j(ρ,ω) at every ω>0, monotone spectral flow implies ω_N^j<ω_ρ^j. Choose any ω strictly between those two roots. Then
    λ_j(ρ,ω)<D²<ν_j(4ρ,ω),
which by the preceding nonmonotone offset result yields at least two distinct original offsets ε_left<ρ<ε_right solving the actual integer-square vertex condition at exactly the same mass
    M=(ℓ_Pl √k_j)/(2G)(1−ω)>0.
It is genuinely exterior since ω>0. This establishes actual occurrence not just the abstract possibility suggested by the source. The resulting two solutions live in distinct original superselection lattice sectors for the same fixed radial labels and mass. Whether and how their label becomes an additional Dirac observable after imposing all graph constraints and diffeomorphism group averaging remains a separate question. No all-M or all-integer spectral coverage theorem is inferred, and we do not claim every graph simultaneously realizes both choices at every vertex.

## Status

Companion GOPExteriorOffsetMonotonicity verifies finite square and boundary-cancellation normalization algebra. The true form convergence, strict minmax and multiple actual integer-square constraint-sector spectral flow are analytical proofs. This settles the original posed question of global monotonicity and proves a physically realizable multiple-sector phenomenon at a vertex, without any full-project build or numerical parameter sweep.
