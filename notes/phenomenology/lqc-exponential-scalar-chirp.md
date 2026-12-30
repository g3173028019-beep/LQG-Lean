[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual exponential canonical scalar in effective LQC: rigorous accumulating chirp and exact test-field stationary-phase UV transfer

Primary source: Cailleteau, Cardoso, Vandersloot and Wands, *Singularities in loop quantum cosmology*, arXiv:0808.0190, https://arxiv.org/pdf/0808.0190, Eqs.(1)–(7), Fig.1. It finds infinitely frequent bounce/recollapse oscillations and a finite-time scalar singularity for the original canonical scalar with negative exponential potential. The source analytically approximates the divergent scalar by setting total density to zero. Here use the exact original source equations without that approximation to derive the accumulating Hubble chirp, metric regularity and an explicit ordinary minimally coupled spectator transfer asymptotic. This is an actual scalar-field matter Hamiltonian, independent of the preceding phenomenological pressure-pole model.

## 1. Exact original solution on the canonical negative-exponential branch

Take κ²=8πG, γ and area gap in the effective density constant ρ_c>0, V(φ)=−U exp(λκ φ), U>0, λ>0, and expanding scalar direction φ_dot>0 as in the source canonical Fig.1 initial condition. Define y=exp(−λκφ/2). Then the true matter density and pressure satisfy

    ρ=φ_dot²/2−U/y²,      ρ+P=φ_dot²,
    0≤ρ≤ρ_c,     φ_dot=√(2U/y²+2ρ).

The sign of φ_dot cannot switch while y>0 because the right hand squared speed is strictly positive. Therefore

    y_dot = −c √(1+(ρ/U)y²),    c=λκ√(U/2)>0.

Use the exact angle lift of the source effective Friedmann curve,

    ρ=ρ_c sin²θ,   H=H_max sin(2θ),   H_max=κ√ρ_c/(2√3)>0.

The two original scalar conservation/Friedmann equations give away from the turning points, and by the smooth Hamiltonian lift through them,

    θ_dot=−(3H_max/ρ_c) φ_dot².

One can alternatively take these two coupled smooth ODEs for (y,θ) as an exact construction: their smooth solution for y>0 defines φ,ρ,H satisfying the source constraint and conservation everywhere, including the turning points by continuity; differentiating H gives the source Raychaudhuri equation, and conservation plus φ_dot>0 gives the source Klein–Gordon equation. The lift includes the source ordinary bounce initial condition θ=π/2 (H=0,ρ=ρ_c).

Since y_dot≤−c<0, y reaches zero in finite proper time t_s, and no earlier positive-y endpoint of the coupled ODE is possible: on a compact positive y interval all derivatives of the angle and y remain bounded, so standard local existence continues them. Write τ=t_s−t. From the actual bounded density, y_dot=−c[1+O(y²)] and integration yields uniformly

    y=c τ+O(τ³),    φ_dot²=2U/(c²τ²)+O(1).

No assumption that ρ→0 is made. Indeed it will not converge. Set D=6H_max U/(ρ_c c²)=12H_max/(ρ_c λ²κ²)>0. Then the exact angle has

    θ_dot=−D/τ²+O(1),
    θ=−D/τ+θ0+O(τ),

where the remainder after the leading singular term and its finite offset has derivative bounded in τ. This follows by integrating the uniformly bounded remainder of the actual angle ODE to its finite limit. Consequently

    H=H_max sin(−2D/τ+2θ0+O(τ)).

The source oscillation consists of infinitely many genuine critical and zero-density turning points accumulating at t_s, and H has no limit. Also ρ=ρ_c sin²θ has subsequences tending to both 0 and ρ_c; setting ρ=0 was only justified relative to the separately divergent kinetic/potential terms in obtaining the scalar asymptotic, not as a genuine density limit.

Since H bounded, a(t)→a_s>0. More sharply ∫_0^τ sin(−2D/u+2θ0)du=O(τ²) by u↦1/u and an integration by parts of u^-2 sin(phase), and replacing its phase by the exact O(u)-modified phase changes the integral by O(τ²). Thus

    a(t)=a_s+O(τ²).

The metric is locally Lipschitz approaching the endpoint, and a is differentiable at the endpoint with one-sided difference quotient tending to zero, but a_dot=aH has no limit. It admits a continuous positive locally Lipschitz FLRW continuation, but not a C¹ symmetry-preserving comoving FLRW matching with the same cosmic proper time and a_dot continuous. Invariant curvature is unbounded and excludes a C² extension along this event.

## 2. Physical tidal integrals: signed vs absolute, and weak extension

The exact time derivative is H_dot=2H_max cos(2θ) θ_dot. It is unbounded, with both signs and arbitrarily rapid phase; it is not pointwise tending to ±∞. The absolute variation ∫|H_dot| dt diverges as τ^-1, and the weighted absolute integral ∫τ|H_dot|dt diverges logarithmically. For example change to u=1/τ: the phase is −2D u+2θ0+O(u^-1), and on a fixed positive fraction of every late period |cos(2θ)|≥1/2, while θ_dot=−D/τ²+O(1). This proves the divergence without an oscillatory sign approximation. The signed first primitive of H_dot is bounded but has no endpoint limit; its second primitive converges because H is bounded and integrable.

For null FLRW geodesic with conserved nonzero comoving momentum P0, dλ_aff=a/P0 dt and R_ab k^a k^b=−2P0² H_dot/a². Thus the absolute single and absolute weighted-double Ricci tidal integrals likewise diverge (a_s>0 and bounded ratios of remaining affine and proper times). The signed first Ricci tidal integral, by integration by parts of H_dot/a, is a bounded oscillatory boundary term plus a convergent integral of H²/a; it has no endpoint limit. Its signed double integral has a finite limit. The absolute and signed criteria must not be conflated, and these facts alone do not label the singularity Tipler-strong in the sense of destruction of Jacobi volume. Indeed the actual comoving Jacobi separation is a(t) times a constant vector and stays nonzero. Conserved spatial momenta yield finite limiting timelike/null velocities and unique continuation once a positive locally Lipschitz scale-factor continuation is specified, by integrating their FLRW first integrals. This is compatible with the source's qualified geometric geodesic extension remark; it is a more precise oscillatory case than a pressure pole with an integrable curvature absolute value.

## 3. Exact ordinary minimal scalar propagation through the chirped endpoint

Prescribe the explicit local passive metric experiment: keep the actual source solution through a left neighborhood of t_s, join its earlier regular portion smoothly to a static past, and choose the static a=a_s immediately to the right of the endpoint. Because a−a_s=O(τ²) but a_dot oscillates, this is a positive Lipschitz extension, differentiable at the endpoint itself; it is not a C¹ metric nor claimed to solve the same diverging scalar matter beyond the event. Use the ordinary minimally coupled massless test scalar χ, no anomaly-deformed perturbation operator, and conformal time η=0 at the event. The equation in variables (χ,π=a²χ') is a first-order system with continuous coefficients

    χ'=π/a²,   π'=−a² k² χ,

thus unique exact mode propagation across this metric continuation for every fixed k. The commonly used potential a''/a is not absolutely integrable here, so applying the ordinary L¹-potential Volterra estimate of a previous packet would be incorrect. Instead use the variables q=aχ, p=aχ' (bounded measurable coefficients suffice):

    q'=p+ℋ q,   p'=−k²q−ℋ p,   ℋ=a'/a=aH.

The exact static in/out frequency decomposition is

    q=(α e^-ikη+β e^ikη)/√(2k),
    p=−i√(k/2)(α e^-ikη−β e^ikη),

so the equations enforce, almost everywhere on the entire interval,

    α'=ℋ e^(2ikη) β,   β'=ℋ e^(-2ikη) α,

with α_in=1, β_in=0. In static regions ℋ=0 and these coefficients are the actual Bogoliubov constants. This first-order system preserves |α|²−|β|² exactly.

Let s=−η>0 on the actual left chirped segment. Since a=a_s+O(τ²), τ=a_s s+O(s³) and dτ/ds=a_s+O(s²). The exact phase and amplitude can be written

    ℋ(-s)=a(-s) H_max sin(−A/s+φ0+r(s)),
    A=2D/a_s>0,    r(s)=O(s), r'(s)=O(1).

Both the exact amplitude a(-s) and the error phase factors exp(±ir(s)) are uniformly Lipschitz, with amplitude limit a_s. This follows from the angle remainder derivative bound and the cited τ(s) conversion.

## 4. Exact leading stationary-phase transfer and higher-order control

Define the oscillatory primitive F_k(v)=∫_{-∞}^v ℋ(η)e^-2ikη dη. Its uniform bound is O(k^-3/4) on the full experiment, including partially integrated endpoints. To verify it, separate smooth exterior (integration by parts O(k^-1)) and the two sine carriers on the local interval. Their phases in s are ±A/s+2ks. The negative carrier −A/s has strictly positive monotone derivative with |phase'|≥2k; integration by parts with bounded variation amplitude gives O(k^-1). The positive carrier has one stationary point s0=√[A/(2k)], and its second derivative there is 2A/s0³ of order k^(3/2). Isolate a neighborhood of width k^-3/4; its contribution is bounded by the width times amplitude. Outside that neighborhood the monotone derivative has magnitude at least a constant times k^(3/4); integrating by parts with its monotone reciprocal and bounded variation amplitude gives the same bound, uniformly for any truncation of the integration interval. Near s=0 the reciprocal derivative vanishes, so no boundary defect is introduced.

This primitive suffices to control the exact nonlinear mixing rather than merely use first Born. Integration by parts of β(v)=∫ℋ e^-2ikη α dη gives

    β(v)=F_k(v)α(v)−∫_{-∞}^v F_k α' dη.

With ||α−1||∞≤||ℋ||₁||β||∞ and |α'|≤|ℋ| |β|, this implies for sufficiently large k

    ||β||∞=O(k^-3/4),   ||α−1||∞=O(k^-3/4),
    β_out=F_k(+∞)+O(k^-3/2).

All constants here are on the fixed finite support of ℋ, bounded independently of k. In particular higher-order mode mixing cannot cancel the leading stationary phase.

For the full primitive the unique stationary carrier +A/s+2ks dominates. Its amplitude at s0 tends to a_s H_max/(2i) with the sign and constant phase from the second sine term. The other carrier contributes O(k^-1). For an explicit leading estimate scale s=s0 z on a fixed neighborhood of z=1; the phase is √(2Ak)(z+1/z) with positive second derivative 2√(2Ak) at 1. The amplitude differs from its constant limit by O(s0) there, contributing O(s0²)=O(k^-1) by an absolute bound; away from this neighborhood derivatives have magnitude ≥c k in original s, giving O(k^-1). Ordinary nondegenerate one-dimensional stationary phase for the constant-amplitude localized term gives

    F_k(+∞) = −(a_s H_max/(2i)) e^-iφ0
                 √π A^(1/4) (2k)^(-3/4)
                 exp[i(2√(2Ak)+π/4)] + O(k^-1).

The sign/phase changes if frequency conventions change, but the magnitude is exact to leading order. Therefore in the chosen original test-field propagation,

    |β_k|² = π a_s² H_max² √A / 2^(7/2) · k^-3/2
                + O(k^-7/4).

Unlike the integrable single pressure-pole cusp from the earlier packets, this strongly chirped scalar-induced geometry produces an actual stationary point whose location scales as k^-1/2. The UV divergence in the continuum number-density integral ∫k²|β|² is proportional to cutoff^(3/2), and ordinary produced energy ∫k³|β|² in the static out region is proportional to cutoff^(5/2). The finite torus lattice count yields the same powers. Thus the exact ordinary spectator mode transfer is not unitarily implementable in the usual ultraviolet-unrestricted Fock representation, although each individual scalar mode propagates uniquely through the explicit positive continuous metric continuation.

The result uses the actual source negative-exponential scalar model in the effective equations, with a specified passive extension, not a claim that such a diverging scalar matter solution continues or that full LQG perturbation/backreaction must behave this way. A physical ultraviolet cutoff, full quantum geometry, or a different spacetime completion may change the interpretation. The source's numerical accumulating oscillation is rigorously supported; the sharper Hubble chirp, absence of a continuous H limit, precise absolute/signed curvature tests, and actual stationary-phase test-field transfer are additional results.

Lean boundary: LQCExponentialScalarChirp.lean gives finite exact density and oscillator-mixing algebra. The scalar ODE blow-up, oscillatory curvature, uniform primitives, exact transfer estimates and stationary phase are analytic proofs separate from kernel checks.
